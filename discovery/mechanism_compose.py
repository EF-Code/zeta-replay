"""Compose a verified binary digit-set truncation proof mechanism at new arities.

The source pattern is extracted from a prior successful ZetaReplay proof.
A small typed proof compiler recursively applies this local operator to
novel expression trees. The finite checks are independent of the compiler.
"""
from __future__ import annotations
import argparse,hashlib,json,re,subprocess,os,random
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from discovery.mechanism_library import invoke,audited,tally,dump,ROOT

SOURCE=ROOT/"experiments/erdos-composition/Certificates.lean"
PLAN=(
 (3,(8,13,21),"left"),(3,(9,16,27),"right"),(3,(11,19,31),"balanced"),(3,(13,22,37),"left"),
 (4,(13,23,37,53),"balanced"),(4,(14,24,38,54),"left"),(4,(17,29,43,71),"right"),(4,(19,32,47,73),"balanced"),
 (5,(19,31,47,67,89),"balanced"),(5,(20,34,51,73,97),"left"),(5,(23,37,59,83,107),"right"),(5,(29,41,61,89,113),"balanced")
)

def power_depth(b,z):
    k=0
    while b**k<=z:k+=1
    return k

def vals(b,k):
    s={0}
    for j in range(k):s|={x+b**j for x in s}
    return s

def sums(sets):
    out={0}
    for x in sets:out={a+b for a in out for b in x}
    return out

def tree(n,style,start=0):
    if n==1:return start
    k=n-1 if style=="left" else 1 if style=="right" else n//2
    return (tree(k,style,start),tree(n-k,style,start+k))

def expr(t,bases,depths):
    if isinstance(t,int):return f"(zrDigits {bases[t]} {depths[t]})"
    return f"(zrSums {expr(t[0],bases,depths)} {expr(t[1],bases,depths)})"

def freeze():
    out=[]
    for i,(n,bs,style) in enumerate(PLAN):
        t=tree(n,style)
        # Fresh base tuples absent from previous experiments. Pick gaps by stable
        # hash, not by proof outcome, with modest finite certificate sizes.
        candidates=[]
        for z in range(max(bs)+1,max(bs)+51):
            ks=[power_depth(b,z) for b in bs]
            if sum(ks)>15:continue
            present=z in sums([vals(b,k) for b,k in zip(bs,ks)])
            candidates.append((z,ks,present))
        for present in (False,True):
            if present and i%3:continue
            eligible=[x for x in candidates if x[2]==present]
            if not eligible:continue
            z,ks,_=min(eligible,key=lambda x:hashlib.sha256(f"zr-compose-confirm-v2:{i}:{x[0]}".encode()).hexdigest())
            out.append({"id":f"arity{n}-{i}-{'present' if present else 'gap'}","bases":bs,"shape":style,"tree":t,"target":z,"depths":ks,"present":present})
    return out

def extract(lean,work):
    src=SOURCE.read_text()
    r=invoke(lean,src,work)
    if not all(audited(r,n) for n in ("zrPrefix","zrTruncate","zrPairTruncate")):
        raise RuntimeError("source primitive or mechanism did not pass axiom audit")
    pair=src.split("theorem zrPairTruncate ",1)[1].split("\ntheorem ",1)[0]
    split=re.search(r"simp only \[([^\]]+)\] at hm ⊢",pair)
    witness=re.search(r"obtain (⟨[^⟩]+⟩) := hm",pair)
    leaf=re.search(r"\b(zrTruncate)\b",pair)
    if not (split and witness and leaf):raise RuntimeError("unsupported learned mechanism")
    names=split[1];assert set(names.split(", "))=={"zrSums","List.mem_flatMap","List.mem_map"}
    assert witness[1]=="⟨x, hx, y, hy, he⟩"
    return src.split("\ntheorem composition_warmup_62",1)[0],{"source":str(SOURCE.relative_to(ROOT)),"sha256":hashlib.sha256(SOURCE.read_bytes()).hexdigest(),"split_rewrite":names,"witness_pattern":witness[1],"leaf_operator":leaf[1]}

def compile_macro(c,operator,flat=False):
    bs=c["bases"];ks=c["depths"];t=c["tree"];z=c["target"]
    ds=[f"d{i}" for i in range(len(bs))]
    root=expr(t,bs,ks)
    lines=["intro "+" ".join(ds)+" hm",f"have absence : {z} ∉ {root} := by decide","apply absence"]
    # Compile a typed proof tree. The only learned primitives are the verified
    # one-leaf truncation and the two-child witness decomposition.
    counter=0
    def visit(node,depth=0):
        nonlocal counter
        counter+=1;label=f"lift{counter}"
        if isinstance(node,int):
            b,k,d=bs[node],ks[node],ds[node]
            lines.extend([f"have {label} : ∀ x : Nat, x ≤ {z} → x ∈ {expr(node,bs,ds)} → x ∈ {expr(node,bs,ks)} := by",
              "  intro x hx old",f"  have hpow : {z} < {b}^{k} := by decide",
              f"  exact {operator['leaf_operator']} {b} {k} (by decide) {d} x (by omega) old"])
            return label
        if flat and depth>0:
            lines.extend([f"have {label} : ∀ x : Nat, x ≤ {z} → x ∈ {expr(node,bs,ds)} → x ∈ {expr(node,bs,ks)} := by","  intro x hx old","  exact?"])
            return label
        l=visit(node[0],depth+1);r=visit(node[1],depth+1)
        lines.extend([f"have {label} : ∀ z' : Nat, z' ≤ {z} → z' ∈ {expr(node,bs,ds)} → z' ∈ {expr(node,bs,ks)} := by",
          "  intro z' hz hm",# A global simplifier unfolds nested witnesses and breaks the
          # imported operator interface. Focus the learned rewrites at the outer node.
          f"  rw [{', '.join(operator['split_rewrite'].split(', ')[:2])}] at hm ⊢",
          "  obtain ⟨x, hx, hmap⟩ := hm",
          f"  rw [{operator['split_rewrite'].split(', ')[2]}] at hmap",
          "  obtain ⟨y, hy, he⟩ := hmap",
          f"  refine ⟨x, {l} x (by omega) hx, ?_⟩",
          f"  rw [{operator['split_rewrite'].split(', ')[2]}]",
          f"  exact ⟨y, {r} y (by omega) hy, he⟩"])
        return label
    label=visit(t)
    lines.append(f"exact {label} {z} (by decide) hm")
    return "\n".join(lines)

def statement(c):
    n=len(c["bases"])
    return ": ∀ ("+" ".join(f"d{i}" for i in range(n))+" : Nat), "+str(c["target"])+" ∉ "+expr(c["tree"],c["bases"],[f"d{i}" for i in range(n)])

def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",required=True);p.add_argument("--out",type=Path,required=True);p.add_argument("--workers",type=int,default=4);a=p.parse_args()
    lean=str(Path(a.lean).resolve());out=a.out.resolve();out.mkdir(exist_ok=True,parents=True);work=out/"work";work.mkdir(exist_ok=True)
    src,op=extract(lean,work)
    module="ZrComposeContext";f=work/(module+".lean");f.write_text(src)
    env=os.environ.copy();env["LEAN_PATH"]=str(work)
    r=subprocess.run([lean,"-o",str(work/(module+".olean")),str(f)],cwd=work,env=env,capture_output=True,text=True)
    if r.returncode:raise RuntimeError(r.stderr+r.stdout)
    cases=freeze();dump(out/"cases.json",cases);dump(out/"operator.json",op)
    print("FROZEN",len(cases),hashlib.sha256((out/"cases.json").read_bytes()).hexdigest(),flush=True)
    def score(c):
        st=statement(c);bs,ks,t,z=c["bases"],c["depths"],c["tree"],c["target"]
        # All arms have the same fixed primitives, including source pair theorem.
        # The finite membership/inmembership judgment is independently verified.
        finite=": "+("" if c["present"] else "¬ ")+f"({z} ∈ {expr(t,bs,ks)})"
        # A positive membership certificate is an explicit counterexample to absence.
        witness=tally(lean,work,env,module,finite,[("decide","set_option maxRecDepth 8192")],1)
        if not witness["proved"]:return {**c,"statement":st,"excluded":"finite certificate exceeds budget","certificate":witness}
        arms={}
        for name,programs in {
         "primitive":["intro; simp_all [zrSums, zrDigits]","intro; omega","intro; grind","exact?"],
         "pair_only":[compile_macro(c,op,True)],
         "recursive":[compile_macro(c,op,False)]
        }.items():
            arms[name]=tally(lean,work,env,module,st,[(p,"set_option maxRecDepth 8192") for p in programs],4)
        if c["present"] and any(a["proved"] for a in arms.values()):raise AssertionError("false target accepted")
        print(c["id"],z,{k:v["proved"] for k,v in arms.items()},flush=True)
        return {**c,"statement":st,"arms":arms,"finite_certificate":witness}
    with ThreadPoolExecutor(a.workers) as ex:rows=list(ex.map(score,cases))
    dump(out/"results.json",{"operator":op,"rows":rows,"cases_sha256":hashlib.sha256((out/"cases.json").read_bytes()).hexdigest(),"max_rec_depth":8192})
    for name in ("primitive","pair_only","recursive"):
        print(name,sum(r.get("arms",{}).get(name,{}).get("proved",False) for r in rows),flush=True)
if __name__=="__main__":main()
