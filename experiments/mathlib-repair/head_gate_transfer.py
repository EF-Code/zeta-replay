"""Compare scope-only and conclusion-relation retrieval on fresh Finset modules."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess

from mine import FILES, REV, digest, run, select
from structural_choices import RESIDUAL
from typed_choices import inspect, write

MODULES=("Grade","Slice","Finsupp","NAry","Lattice/Fold")
ARMS=dict(scope="zr_head_scope",relation="zr_head_relation")
TAG="zr-head-json "
NAME=re.compile(r"[\w.'?!]+")


def names(receipt):
    items=[s[len(TAG):] for s in receipt["infos"] if s.startswith(TAG)]
    if len(items)!=1:
        raise ValueError(("missing or ambiguous rank receipt",receipt))
    result=json.loads(items[0])
    if not isinstance(result,list) or len(result)>8 or len(result)!=len(set(result)):
        raise ValueError("invalid name shortlist")
    return result


def run_family(a, module):
    path=f"Mathlib/Data/Finset/{module}.lean"
    raw=(a.mathlib/path).read_bytes()
    if raw!=subprocess.check_output(["git","-C",str(a.mathlib),"show",f"{REV}:{path}"]):
        raise ValueError("dirty source: "+path)
    base=raw.decode()
    rows=select(base,path,5)
    if not rows:
        raise ValueError("empty cohort: "+path)
    pos=run(a.lean,base,rows,{r["id"]:r["chosen"] for r in rows},"source")
    split=base.index("\nmodule\n")+len("\nmodule\n")
    src=base[:split]+"\nmeta import PremiseRank\n"+base[split:]
    rows=[r|dict(anchor=r["anchor"]+2) for r in rows]
    lookup=[(r,arm,tac) for r in rows for arm,tac in ARMS.items()]
    ranking=inspect(a.lean,src,[(r,tac) for r,_,tac in lookup],details=True)
    by_id={r["id"]:dict(id=r["id"],family=path,line=r["line"],state=pos[r["id"]]["state"],
                        rankings={},statistics={}, trials={}) for r in rows}
    for (r,arm,_),receipt in zip(lookup,ranking,strict=True):
        rr=by_id[r["id"]]
        if receipt["state"]!=rr["state"]:
            raise ValueError("rank import changed the goal")
        rr["rankings"][arm]=names(receipt)
        rr["statistics"][arm]=[x for x in receipt["infos"] if x.startswith("zr-rank ")]
    pairs=[]
    for r in rows:
        rr=by_id[r["id"]]
        good=lambda n: bool(NAME.fullmatch(n)) and not n.startswith(("ZetaReplay.","_private.","zrProbe"))
        usable={arm:[n for n in cand if good(n)] for arm,cand in rr["rankings"].items()}
        rr["arms"]=usable
        pairs.extend((r,n) for n in dict.fromkeys(["",*usable["scope"],*usable["relation"]]))
    case=lambda r,n:(r,"intros\n"+("apply "+n if n else "skip"))
    starters=[]
    finishers=[]
    for i in range(0,len(pairs),48):
        batch=pairs[i:i+48]
        cases=[case(r,n) for r,n in batch]
        starters.extend(inspect(a.lean,src,cases,audit=True))
        finishers.extend(inspect(a.lean,src,[(r,t+"\n"+RESIDUAL) for r,t in cases],audit=True))
    initial={}
    for (r,n),x,y in zip(pairs,starters,finishers,strict=True):
        rr=by_id[r["id"]]
        if x["state"]!=rr["state"] or y["state"]!=rr["state"]:
            raise ValueError("replay changed the goal")
        if not n:
            initial[r["id"]]=x["residual"]
        status=x["label"]
        if status=="progressed" and initial[r["id"]]==x["residual"]:
            status="unchanged"
        rr["trials"][n or "direct"]=dict(application=status,closed=y["label"]=="closed")
    return path,digest(raw),list(by_id.values())


def metrics(rows):
    def policy(arm):
        selected=[]
        totals=Counter()
        for r in rows:
            candidates=[r["trials"][n] for n in r["arms"][arm]]
            empty=dict(application="empty",closed=False)
            first=candidates[0] if candidates else empty
            usable=[x for x in candidates if x["application"] in {"progressed","closed"}]
            chosen=usable[0] if usable else empty
            totals["candidates"]+=len(candidates)
            totals["goals_with_candidates"]+=bool(candidates)
            totals["top1_progress"]+=first["application"] in {"progressed","closed"}
            totals["top1_closed"]+=first["closed"]
            totals["any_progress"]+=bool(usable)
            totals["first_checked_closed"]+=chosen["closed"]
            totals["any_closed"]+=any(x["closed"] for x in candidates)
            if first["closed"]:
                selected.append(r["id"])
        return dict(totals)|dict(top1_closed_ids=selected)
    return dict(goals=len(rows),direct_closed=sum(r["trials"]["direct"]["closed"] for r in rows),
                **{a:policy(a) for a in ARMS})


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib",type=Path,required=True)
    p.add_argument("--lean",required=True)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    if subprocess.check_output(["git","-C",str(a.mathlib),"rev-parse","HEAD"],text=True).strip()!=REV:
        raise ValueError("unpinned Mathlib revision")
    for m in MODULES:
        FILES[f"Mathlib/Data/Finset/{m}.lean"]="head_gate_transfer"
    all_rows=[]
    source={}
    with ThreadPoolExecutor(2) as ex:
        for f,sha,rr in ex.map(lambda m:run_family(a,m),MODULES):
            source[f]=sha
            all_rows.extend(rr)
            print(f,len(rr),flush=True)
    summary=metrics(all_rows)|dict(mathlib_rev=REV,source_sha256=source,
                                   by_family={f:metrics([r for r in all_rows if r["family"]==f]) for f in source})
    a.out.mkdir(parents=True,exist_ok=True)
    write(a.out/"head-gate-transfer.json",all_rows)
    write(a.out/"head-gate-transfer-summary.json",summary)
    print(summary,flush=True)


if __name__=="__main__":
    main()
