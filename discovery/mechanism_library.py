"""Learn restricted proof skeletons from archived verified Lean proof bodies.

No language-model weights; trial arms see goal statements and definitions only.
"""
from __future__ import annotations
import argparse
from collections import Counter,defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib,json,os,re,subprocess,tempfile,time
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
TRAIN=(
 "experiments/complement-discovery/Verified.lean",
 "experiments/program-cost-transfer/Certificates.lean",
 "experiments/counterexample-revision/Certificates.lean",
)
HOLDOUT=ROOT/"experiments/mechanism-library/holdout.json"
ALLOWED={"Classical.choice","propext","Quot.sound"}
BUDGET=6
HEARTBEATS=150000
TIMEOUT=12
DECL=re.compile(r"(?m)^theorem\s+(\w+)\s*(.*?)\s*:= by\s*(.*?)(?=\n(?:theorem |#print |end |namespace |def |-- )|\Z)",re.S|re.M)
# Only the restricted syntax used by the archived proof files is mined.
BINDER=re.compile(r"\((\w+(?:\s+\w+)*)\s*:\s*(Nat|List\s+\w+|ZrTree)\)")
TOKEN=re.compile(r"[A-Za-z_]\w*(?:\.\w+)*")
CORE=re.compile(r"(?:Nat|List)\.\w+(?:\.\w+)*")

def digest(x):return hashlib.sha256(x).hexdigest()
def dump(p,x):p.write_text(json.dumps(x,indent=2,ensure_ascii=False,sort_keys=True)+"\n")

def invoke(lean,src,work,env=None):
    with tempfile.TemporaryDirectory(dir=work) as td:
        f=Path(td)/"Trial.lean";f.write_text(src)
        start=time.perf_counter()
        try:
            r=subprocess.run([lean,"--json",str(f)],capture_output=True,text=True,timeout=TIMEOUT,env=env)
        except subprocess.TimeoutExpired:return {"state":"timeout","seconds":time.perf_counter()-start}
        msgs=[]
        for line in (r.stdout+"\n"+r.stderr).splitlines():
            try:msgs.append(json.loads(line).get("data",""))
            except json.JSONDecodeError:msgs.append(line)
        out="\n".join(map(str,msgs))
        return {"state":"rejected" if r.returncode else "compiled","seconds":time.perf_counter()-start,"output":out}

def audited(rec,name):
    if rec["state"]!="compiled":return False
    out=rec["output"]
    if re.search(r"\bsorry(?:Ax)?\b",out):return False
    deps=re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]",out)
    if deps:return {x.strip() for x in deps[1].split(",") if x.strip()}<=ALLOWED
    return f"'{name}' does not depend on any axioms" in out

def learn(lean,work):
    traces=[];sources=[]
    for rel in TRAIN:
        p=ROOT/rel;text=p.read_text()
        src=text
        declarations=list(DECL.finditer(src))
        def qualified(m):
            stack=[]
            for hit in re.finditer(r"(?m)^(namespace|end)\s+([A-Za-z_]\w*)",src[:m.start()]):
                if hit[1]=="namespace":stack.append(hit[2])
                elif stack and stack[-1]==hit[2]:stack.pop()
            return ".".join(stack+[m[1]])
        # Append audit commands for top-level eligible declarations even if the source omitted them.
        # All named source certificate proofs are rechecked by Lean first.
        rec=invoke(lean,src+"\n"+"\n".join("#print axioms "+qualified(m) for m in declarations)+"\n",work)
        if rec["state"]!="compiled" or re.search(r"\bsorry(?:Ax)?\b",rec.get("output","")):
            raise RuntimeError((rel,rec))
        sources.append({"path":rel,"sha256":digest(p.read_bytes()),"seconds":rec["seconds"]})
        for m in declarations:
            name,stmt,body=m.groups()
            if not audited(rec,qualified(m)):continue
            if "¬" in stmt or not re.search(r"\b(?:omega|simp)\b",body):continue
            if not re.search(r"\b(?:induction|simp only)\b",body):continue
            # Exclude proof forms outside the tiny parser; no arbitrary Lean code generation.
            if not re.search(r"\b(?:simp only|simp_all)\b",body):continue
            sk="induct_cases" if "induction" in body and re.search(r"\bcases\s+\w+",body) else "induct" if "induction" in body else "simplify"
            facts=sorted(set(CORE.findall(body)))
            traces.append({"name":name,"source":rel,"statement":stmt.strip(),"body":body.strip(),"skeleton":sk,"core":facts})
    # Avoid duplicated theorem statements or proof-body copies counting as evidence.
    unique={}
    for t in traces:unique.setdefault((t["statement"],t["body"]),t)
    traces=list(unique.values())
    counts=Counter(t["skeleton"] for t in traces)
    common=Counter(f for t in traces for f in t["core"])
    # Only core premise names recurring in verified source proofs.
    lemmas=sorted(x for x,n in common.items() if n>=2)
    # Learn whether a concat-to-additive homomorphism schema was present.
    additive=[]
    for t in traces:
        m=re.search(r"\b(\w+)\s*\(xs\s*\+\+\s*ys\)\s*=\s*\1\s+xs\s*\+\s*\1\s+ys\s*\Z",t["statement"])
        if m:additive.append({"name":t["name"],"operator":m[1]})
    if not traces or not counts.get("induct_cases"):raise RuntimeError("no usable training traces")
    return {"sources":sources,"traces":traces,"counts":dict(counts),"core_lemmas":lemmas,"additive_schema":additive}

def prepare(lean,work,holdout):
    env=os.environ.copy();env["LEAN_PATH"]=str(work)
    modules={}
    for family,data in holdout["families"].items():
        name="Zr_"+family
        f=work/(name+".lean");f.write_text("import Lean\nset_option linter.unusedSimpArgs false\n"+data["prelude"]+"\n")
        r=subprocess.run([lean,"-o",str(work/(name+".olean")),str(f)],cwd=work,capture_output=True,text=True,env=env)
        if r.returncode:raise RuntimeError(r.stderr+r.stdout)
        modules[family]=name
    return modules,env

def binders(stmt):return [(n,t) for ns,t in BINDER.findall(stmt) for n in ns.split()]
def defs(prelude):return re.findall(r"(?m)^def\s+(\w+)",prelude)
def proof_src(module,stmt,tactic,prefix=""):
    return f"import {module}\nset_option maxHeartbeats {HEARTBEATS}\nset_option linter.unusedSimpArgs false\n{prefix}\ntheorem zr_target {stmt} := by\n"+"\n".join("  "+l for l in tactic.splitlines())+"\n#print axioms zr_target\n"

def primitive_pool(stmt,ds):
    args=", ".join(ds)
    out=["rfl","simp_all ["+args+"]","omega","grind","exact?"]
    for v,t in binders(stmt):
        out.append(f"induction {v} <;> simp_all [{args}]")
        out.append(f"induction {v} <;> simp_all [{args}] <;> omega")
        if t.startswith("List"):
            out.append(f"induction {v} with\n| nil => simp_all [{args}]\n| cons x xs ih => cases x <;> simp_all [{args}] <;> omega")
    return out

def strong_pool(stmt,ds):
    # Human-designed generic induction baseline with the same definitions.
    args=", ".join(ds)
    out=[]
    for v,t in binders(stmt):
        out.append(f"induction {v} <;> simp_all [{args}] <;> omega")
        if t.startswith("List"):
            out.append(f"induction {v} with\n| nil => simp_all [{args}]\n| cons x xs ih => cases x <;> simp_all [{args}] <;> omega")
    return out+["(simp_all ["+args+"]; omega)","grind","exact?","rfl"]

def macro_pool(stmt,ds,learned,shuffle=False):
    args=", ".join(ds+learned["core_lemmas"])
    pool=[]
    kinds=sorted(learned["counts"],key=lambda k:(-learned["counts"][k],k))
    for k in kinds:
        if k=="simplify":pool.append(f"simp only [{args}] <;> omega")
        for v,typ in binders(stmt):
            if k=="induct":
                pool.append(f"induction {v} <;> simp_all only [{args}] <;> omega")
            elif k=="induct_cases" and typ.startswith("List"):
                pool.append(f"induction {v} with\n| nil => simp_all only [{args}]\n| cons x xs ih => cases x <;> simp_all only [{args}] <;> omega")
    if shuffle:
        # Frequency and candidate count preserved, but ordering of dependent operations reversed.
        pool=[x.replace("simp_all only [","omega <;> simp_all only [").replace("simp only [","omega <;> simp only [") for x in pool]
    return list(dict.fromkeys(pool+strong_pool(stmt,ds)))[:BUDGET]

def lexical_pool(stmt,learned):
    q=set(TOKEN.findall(stmt));rows=sorted(learned["traces"],key=lambda x:(-len(q&set(TOKEN.findall(x["statement"]))),x["name"]))
    return list(dict.fromkeys(t["body"] for t in rows))[:BUDGET]

def additive_ops(prelude,stmt,learned):
    if not learned["additive_schema"]:return []
    # Statement symbols are used only for retrieval. This parser recognizes unary list-to-Nat definitions.
    found=re.findall(r"(?m)^def\s+(\w+)\s*:\s*List\s+(\w+)\s*→\s*Nat",prelude)
    tokens=set(TOKEN.findall(stmt))
    return [(f,t) for f,t in found if f in tokens]

def tally(lean,work,env,module,stmt,scripts,budget=BUDGET):
    attempts=[]
    for tactic,prefix in scripts[:budget]:
        src=proof_src(module,stmt,tactic,prefix)
        rec=invoke(lean,src,work,env)
        ok=audited(rec,"zr_target")
        item={"proof":tactic,"prefix":prefix,"state":"proved" if ok else rec["state"] if rec["state"]!="compiled" else "audit_rejected","seconds":rec["seconds"]}
        if ok:item["source"]=src;item["axiom_output"]=rec["output"]
        else:item["diagnostic"]=rec.get("output","")[:400]
        attempts.append(item)
        if ok:break
    return {"proved":bool(attempts and attempts[-1]["state"]=="proved"),"attempts":attempts}

def library_arm(lean,work,env,module,stmt,prelude,ds,learned):
    # Same total call budget: spend one or more calls synthesizing auxiliary lemmas.
    candidate=[]
    # Use the training-mined additive schema, not target proofs or reference lemmas.
    args=", ".join(ds+learned["core_lemmas"])
    for op,typ in additive_ops(prelude,stmt,learned):
        helper=f"(xs ys : List {typ}) : {op} (xs ++ ys) = {op} xs + {op} ys"
        t=f"induction xs with\n| nil => simp_all only [{args}, List.nil_append]\n| cons x xs ih => cases x <;> simp_all only [{args}, List.cons_append] <;> omega"
        rec=tally(lean,work,env,module,helper,[(t,"")],1)
        candidate.extend([{"role":"auxiliary",**a} for a in rec["attempts"]])
        if rec["proved"]:
            prefix="theorem zr_aux "+helper+" := by\n"+"\n".join("  "+l for l in t.splitlines())+"\n"
            # Entire auxiliary body is repeated in the target file and dependencies audited transitively.
            scripts=[(f"simp only [{', '.join(ds)}, zr_aux] <;> omega",prefix),(f"simp [{', '.join(ds)}, zr_aux] <;> omega",prefix)]
            scripts += [(p,prefix) for p in macro_pool(stmt,ds+["zr_aux"],learned)]
            target=tally(lean,work,env,module,stmt,scripts,BUDGET-len(candidate))
            return {"proved":target["proved"],"attempts":candidate+[{"role":"target",**a} for a in target["attempts"]]}
    target=tally(lean,work,env,module,stmt,[(p,"") for p in macro_pool(stmt,ds,learned)],max(0,BUDGET-len(candidate)))
    return {"proved":target["proved"],"attempts":candidate+[{"role":"target",**a} for a in target["attempts"]]}

def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",required=True);p.add_argument("--out",type=Path,required=True);p.add_argument("--workers",type=int,default=4);a=p.parse_args()
    out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    work=out/"work";work.mkdir(exist_ok=True)
    lean=str(Path(a.lean).resolve())
    holdout=json.loads(HOLDOUT.read_text())
    learned=learn(lean,work);dump(out/"library.json",learned)
    print("TRAIN",len(learned["traces"]),learned["counts"],learned["core_lemmas"],learned["additive_schema"],flush=True)
    modules,env=prepare(lean,work,holdout)
    module=modules["recurrences"]
    assert not audited(invoke(lean,proof_src(module,": False","sorry"),work,env),"zr_target")
    assert audited(invoke(lean,proof_src(module,": True","trivial"),work,env),"zr_target")
    negatives={}
    for family,stmt in holdout["refutations"].items():
        rec=tally(lean,work,env,modules[family],": "+stmt,[("decide","")],1)
        assert rec["proved"],(family,rec)
        negatives[family]=rec
    def run(task):
        family,name,stmt,truth=task;pre=holdout["families"][family]["prelude"];d=defs(pre);mod=modules[family]
        arms={
            "primitive":primitive_pool(stmt,d),
            "strong":strong_pool(stmt,d),
            "lexical":lexical_pool(stmt,learned),
            "macro":macro_pool(stmt,d,learned),
            "shuffled":macro_pool(stmt,d,learned,True)
        }
        res={key:tally(lean,work,env,mod,stmt,[(p,"") for p in scripts]) for key,scripts in arms.items()}
        res["library"]=library_arm(lean,work,env,mod,stmt,pre,d,learned)
        if not truth and any(x["proved"] for x in res.values()):raise AssertionError("false target accepted")
        print(family,name,{k:(v["proved"],len(v["attempts"])) for k,v in res.items()},flush=True)
        return {"family":family,"name":name,"statement":stmt,"truth":truth,"arms":res}
    tasks=[(f,*row) for f,data in holdout["families"].items() for row in data["cases"]]
    with ThreadPoolExecutor(a.workers) as ex:
        rows=list(ex.map(run,tasks))
    result={"holdout_sha256":digest(HOLDOUT.read_bytes()),"budget":BUDGET,"heartbeat_limit":HEARTBEATS,"timeout":TIMEOUT,"sources":learned["sources"],"negative_certificates":negatives,"rows":rows}
    dump(out/"results.json",result)
    for arm in rows[0]["arms"]:
        print(arm,sum(r["arms"][arm]["proved"] for r in rows if r["truth"]),"/",sum(r["truth"] for r in rows),flush=True)

if __name__=="__main__":main()
