"""Bounded, checkpointed proof-search with structural premise retrieval.

Each result is replayed and verified independently. Persistent bank hits
are exact environment/statement matches and must be rechecked, not trusted.
"""
from __future__ import annotations
import argparse, collections, concurrent.futures, gzip, hashlib, heapq, json, math, os, re, subprocess, tempfile, time
from pathlib import Path
from discovery import textbook_transfer as prior

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/"discovery"
NAME=re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*\Z")
CAP=64
HEARTBEATS=200000
SECONDS=30
FRESH_SALT="zeta-stateful-textbook-v1"
COUNT=3
REGRESSION=("proofnet-17","proofnet-184","proofnet-30","proofnet-352")
ALLOWED=prior.ALLOWED

def sha(x):
    if isinstance(x,str):x=x.encode()
    return hashlib.sha256(x).hexdigest()
def canon(x):return json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(",",":"))
def dump(p,x):p.write_text(json.dumps(x,indent=2,ensure_ascii=False,sort_keys=True)+"\n")

def eligible(root):
    # Same statement-only extraction guard as the prior protocol.
    rev=subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()
    if rev!=prior.REV:raise ValueError("wrong ProofNet revision")
    old=json.loads((ROOT/"experiments/textbook-transfer/cohort.json").read_text())
    old_ids={r["case"] for r in old}
    rows=[]
    for path in sorted((root/"proofnet-verified-latest").glob("proofnet-*.lean")):
        raw=path.read_bytes();clean=prior.COMMENTS.sub("",raw.decode())
        decl=list(prior.DECL.finditer(clean));body=prior.BODY.search(clean)
        if len(decl)!=1 or body is None:continue
        m=decl[0];family=m[1].split("_")[0]
        if family not in prior.FAMILIES:continue
        before=clean[:m.start()].strip();stmt=clean[m.end():body.start()].strip()
        allowed_command=re.compile(r"^(import |open |noncomputable |local notation |set_option |def |abbrev |variable |section|end|attribute |\| )")
        if any(line.strip() and not line[0].isspace() and not allowed_command.match(line) for line in before.splitlines()):continue
        if re.search(r"\b(sorry|admit|axiom|example|theorem|macro|elab)\b",before):continue
        before=before.replace("import Mathlib\n",prior.IMPORTS+"\n") if before!="import Mathlib" else prior.IMPORTS
        if ":=" in stmt or re.search(r"\b(sorry|admit|axiom)\b",stmt):continue
        rows.append(dict(case=path.stem,name=m[1],family=family,sha256=sha(raw),prelude=before,statement=stmt))
    old_stmts={re.sub(r"\s+","",r["statement"]) for r in rows if r["case"] in old_ids}
    fresh=[];seen=set(old_stmts)
    for fam in prior.FAMILIES:
        candidates=sorted((x for x in rows if x["family"]==fam and x["case"] not in old_ids),key=lambda r:sha(FRESH_SALT+":"+r["case"]))
        for r in candidates:
            key=re.sub(r"\s+","",r["statement"])
            if key in seen:continue
            seen.add(key);fresh.append({**r,"cohort":"fresh"})
            if sum(x["family"]==fam for x in fresh)==COUNT:break
    regression=[]
    for c in REGRESSION:
        r=next(x for x in rows if x["case"]==c)
        regression.append({**r,"cohort":"prior-regression"})
    return fresh+regression


def run_lean(lean,work,env,src,timeout=SECONDS):
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        p=Path(tmp)/"Job.lean";p.write_text(src)
        start=time.perf_counter()
        try:
            r=subprocess.run([lean,"--json",str(p)],capture_output=True,text=True,env=env,timeout=timeout)
        except subprocess.TimeoutExpired:return dict(state="timeout",seconds=time.perf_counter()-start,output="")
        msgs=[]
        for line in (r.stdout+"\n"+r.stderr).splitlines():
            if not line.strip():continue
            try:msgs.append(json.loads(line).get("data",""))
            except json.JSONDecodeError:msgs.append(line)
        t="\n".join(map(str,msgs))
        return dict(state="compiled" if r.returncode==0 else "rejected",seconds=time.perf_counter()-start,output=t)

def audit(rec):
    if rec["state"]!="compiled" or re.search(r"\bsorry(?:Ax)?\b",rec["output"]):return False
    deps=re.search(r"'zr_textbook_test' depends on axioms: \[([^\]]*)\]",rec["output"])
    if deps:return {x.strip() for x in deps[1].split(",") if x.strip()}<=ALLOWED
    return "'zr_textbook_test' does not depend on any axioms" in rec["output"]

def prelude(row,engine=False):
    return ("import ProofSearch\n" if engine else "")+row["prelude"]+f"\nset_option maxHeartbeats {HEARTBEATS}\nset_option maxRecDepth 4096\n"

def plain_src(row,steps):
    return prelude(row,True)+f"theorem zr_textbook_test {row['statement']} := by\n"+"\n".join("  "+s for s in steps)+"\n#print axioms zr_textbook_test\n"

def screen_query(row,lean,work,env):
    with tempfile.TemporaryDirectory(dir=work) as td:
        f=Path(td)/"query.json"
        src="import ProofIndex\n"+prelude(row)+f"axiom zr_query {row['statement']}\nzr_export_query {json.dumps(str(f))} for zr_query\n"
        r=run_lean(lean,work,env,src)
        if r["state"]!="compiled" or not f.exists():return {**row,"elaboration":r["state"],"diagnostic":r["output"][:1200]}
        return {**row,"elaboration":"elaborated","query":json.loads(f.read_text())}

def rank_index(index,rows,n=3):
    # Stream types twice; no proof bodies or target reference proofs accessed.
    queries={r["case"]:(set(r["query"]["whole"]),set(r["query"]["conclusion"])) for r in rows if r["elaboration"]=="elaborated"}
    relevant=set().union(*(a|b for a,b in queries.values())) if queries else set()
    df=collections.Counter();total=0
    with index.open() as f:
        for line in f:
            t=json.loads(line);df.update(set(t["conclusion"]) & relevant);total+=1
    idf={x:math.log((total+1)/(df[x]+1)) for x in relevant}
    heaps={k:[] for k in queries}
    with index.open() as f:
        for line in f:
            t=json.loads(line);name=t["name"]
            if not NAME.fullmatch(name) or name.startswith("_") or "._" in name or name.endswith(".recOn"):continue
            con=set(t["conclusion"]);whole=set(t["whole"])
            for key,(q,qc) in queries.items():
                shared=con&qc
                if not shared:continue
                # Rare exact constants, conclusion alignment, low surplus.
                score=sum(idf[x] for x in shared)+0.22*sum(idf[x] for x in whole&q)-0.16*len(con-qc)
                item=(round(score,8),name)
                h=heaps[key]
                if len(h)<n:heapq.heappush(h,item)
                elif item>h[0]:heapq.heapreplace(h,item)
    return {k:[{"lemma":name,"score":score} for score,name in sorted(h,reverse=True)] for k,h in heaps.items()},total


def plans_for(hints=(),enhanced=False):
    intro=["intros"]
    plans=[intro+["assumption"],intro+["rfl"],intro+["simp_all"],intro+["omega"],
           intro+["constructor","all_goals (first | assumption | rfl | simp_all)"],
           intro+["constructor","all_goals (intros; first | assumption | solve_by_elim | omega)"],
           intro+["ext","all_goals simp_all"]]
    if enhanced:
        for h in hints:
            if not NAME.fullmatch(h):raise ValueError("non-identifier premise")
            plans.extend([
              intro+[f"exact {h}"],intro+[f"apply {h}","all_goals (first | assumption | rfl | solve_by_elim | omega)"],
              intro+[f"rw [{h}]","all_goals (first | assumption | rfl | simp_all | omega)"],
              intro+[f"rw [← {h}]","all_goals (first | assumption | rfl | simp_all | omega)"],
              intro+[f"simp_all [{h}]"],
              intro+[f"zr_forward {h}","exact zr_fact"],
              intro+[f"zr_forward {h}","rcases zr_fact with ⟨zr_w, zr_h, zr_unique⟩","refine ⟨zr_w, ?_⟩","intros","first | simpa using zr_h | simp_all"],
              intro+[f"zr_forward {h}","rcases zr_fact with ⟨zr_w, zr_h, zr_unique⟩","refine ⟨zr_w, ?_⟩","intro zr_v","first | simpa using DFunLike.congr_fun zr_h zr_v | simpa using congrFun zr_h zr_v"],
              intro+[f"zr_forward {h}","solve_by_elim"],
            ])
        # Statement-shape-independent witness proposals for group-style goals.
        # The runner supplies no proof-specific witness from prior worked controls.
    plans += [intro+["solve_by_elim"],intro+["exact?"],intro+["grind"]]
    return plans

def encode_plan(plans):
    actions=list(dict.fromkeys(t for p in plans for t in p))
    return actions,[[actions.index(t) for t in p] for p in plans]

def engine_src(row,plans,slots,cap=CAP,dead=False):
    actions,encoded=encode_plan(plans)
    bits=[prelude(row,True),'open Lean Elab Tactic','elab "zr_trial" : tactic => do']
    for i,tac in enumerate(actions):bits.append(f"  let a{i} ← ZetaProofSearch.parseAction {json.dumps(tac,ensure_ascii=False)}")
    arr="#["+", ".join(f"a{i}" for i in range(len(actions)))+"]"
    planarr="#["+", ".join("#["+", ".join(map(str,p))+"]" for p in encoded)+"]"
    bits += [f"  ZetaProofSearch.run {arr} {planarr} {slots} {cap} {'true' if dead else 'false'}",f"theorem zr_textbook_test {row['statement']} := by","  zr_trial","#print axioms zr_textbook_test"]
    return "\n".join(bits)+"\n"

def stats(rec):
    m=re.search(r"ZR_STATS (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)",rec["output"])
    return dict(zip(("actions","plans","saves","restores","peak_slots","skipped_actions","failed_prefix_skips","winner","depth"),map(int,m.groups()))) if m else None

def attempt(row,plans,slots,lean,work,env,cap=CAP,dead=False):
    r=run_lean(lean,work,env,engine_src(row,plans,slots,cap,dead))
    st=stats(r);ok=audit(r) and st is not None
    result={"proved":False,"state":r["state"],"seconds":r["seconds"],"stats":st}
    if not ok:
        result["diagnostic"]=r["output"][:1600]
        return result
    if st["peak_slots"]>slots or st["actions"]>cap:raise AssertionError("budget violation")
    path=plans[st["winner"]][:st["depth"]]
    plain=run_lean(lean,work,env,plain_src(row,path))
    result.update(proved=audit(plain),replay_seconds=plain["seconds"],certificate=path if audit(plain) else None,axiom_report=plain["output"][-1000:])
    if not result["proved"]:result["state"]="replay_rejected"
    return result

def key(row,lock):
    return sha(canon({"statement":row["statement"],"prelude":row["prelude"],"source_sha256":row["sha256"],"lock":lock}))
def lock(lean,proofnet):
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    manifest=proofnet/"lake-manifest.json"
    return {"lean":version,"proofnet":prior.REV,"mathlib_manifest":sha(manifest.read_bytes()),"search":sha((SOURCE/"ProofSearch.lean").read_bytes()),"driver":sha(Path(__file__).read_bytes())}

def run(args):
    work=args.out/"work";work.mkdir(parents=True,exist_ok=True)
    env=os.environ.copy();env["LEAN_PATH"]=str(args.modules)+":"+env.get("LEAN_PATH","")
    lean=str(args.lean.resolve())
    manifest=eligible(args.proofnet)
    dump(args.out/"cohort.json",manifest)
    print("FROZEN",len(manifest),sha((args.out/"cohort.json").read_bytes()),flush=True)
    prior_hints=json.loads((ROOT/"experiments/textbook-transfer/hints.json").read_text())
    if args.prepared:
        if json.loads((args.prepared/"cohort.json").read_text())!=manifest:raise ValueError("prepared cohort drift")
        screened=json.loads((args.prepared/"screen.json").read_text())
        for original,saved in zip(manifest,screened):
            if any(saved[k]!=v for k,v in original.items()):raise ValueError("prepared query drift")
        retrieved=json.loads((args.prepared/"retrieved.json").read_text())
        if retrieved["index_sha256"]!=sha(args.index.read_bytes()):raise ValueError("prepared index drift")
        ranked=retrieved["ranked"];total=retrieved["index_rows"]
    else:
        with concurrent.futures.ThreadPoolExecutor(args.workers) as ex:
            screened=list(ex.map(lambda r:screen_query(r,lean,work,env),manifest))
        relevant=[r for r in screened if r["elaboration"]=="elaborated"]
        ranked,total=rank_index(args.index,relevant,args.top)
    print("SCREENED",collections.Counter((r["cohort"],r["elaboration"]) for r in screened),flush=True)
    dump(args.out/"screen.json",screened)
    relevant=[r for r in screened if r["elaboration"]=="elaborated"]
    dump(args.out/"retrieved.json",{"index_rows":total,"index_sha256":sha(args.index.read_bytes()),"ranked":ranked,"regression_hints":{c:prior_hints[c] for c in REGRESSION}})
    print("RETRIEVED",total,flush=True)
    envlock=lock(lean,args.proofnet)
    def score(row):
        hints=[x["lemma"] for x in ranked[row["case"]]]
        if row["cohort"]=="prior-regression":hints=[prior_hints[row["case"]]["lemma"]]+[h for h in hints if h!=prior_hints[row["case"]]["lemma"]]
        base=plans_for();expanded=plans_for(hints,True)
        arms={}
        for name,plans,slots in [("generic",base,0),("expanded_restart",expanded,0),("expanded_snapshots",expanded,2)]:
            arms[name]=attempt(row,plans,slots,lean,work,env,args.cap)
        print(row["case"],row["cohort"],hints,{k:(v["proved"],v["stats"] and v["stats"]["actions"],v.get("state")) for k,v in arms.items()},flush=True)
        return {**row,"retrieved":hints,"arms":arms}
    rows=[]
    # preserve partial outcomes even in a time-limited execution
    with concurrent.futures.ThreadPoolExecutor(args.workers) as ex:
        for row in ex.map(score,relevant):
            rows.append(row);dump(args.out/"results.json",{"lock":envlock,"cap":args.cap,"rows":rows,"screened":len(screened)})
    bank={}
    for row in rows:
        for arm in ("expanded_snapshots","expanded_restart","generic"):
            a=row["arms"][arm]
            if not a["proved"]:continue
            bank[key(row,envlock)]={"case":row["case"],"cohort":row["cohort"],"statement":row["statement"],"prelude":row["prelude"],"source_sha256":row["sha256"],"proof":a["certificate"],"arm":arm}
            break
    dump(args.out/"proof-bank.json",{"lock":envlock,"entries":bank})
    replays=[]
    for row in rows:
        k=key(row,envlock)
        if k not in bank:continue
        entry=bank[k]
        rec=run_lean(lean,work,env,plain_src(row,entry["proof"]))
        replays.append({"case":row["case"],"cohort":row["cohort"],"key":k,"proved":audit(rec),"seconds":rec["seconds"]})
        assert audit(rec),f"persistent replay failed {row['case']}"
    dump(args.out/"replays.json",replays)
    print("BANK",len(bank),"rechecked",len(replays),flush=True)

def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,required=True);p.add_argument("--proofnet",type=Path,required=True);p.add_argument("--modules",type=Path,required=True);p.add_argument("--index",type=Path,required=True);p.add_argument("--out",type=Path,required=True);p.add_argument("--workers",type=int,default=3);p.add_argument("--top",type=int,default=2);p.add_argument("--cap",type=int,default=CAP);p.add_argument("--prepared",type=Path)
    a=p.parse_args();a.out=a.out.resolve();a.out.mkdir(parents=True,exist_ok=True)
    run(a)
if __name__=="__main__":main()
