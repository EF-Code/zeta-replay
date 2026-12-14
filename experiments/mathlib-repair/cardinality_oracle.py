"""Separate initial-step selection from residual solving on Finset.Card."""
import argparse
from pathlib import Path
import subprocess

from mine import FILES, REV, digest, run, select
from typed_choices import inspect, write

SOURCE = "Mathlib/Data/Finset/Card.lean"
ENGINES = ("assumption", "solve_by_elim (maxDepth := 3)", "exact?", "aesop", "simp_all", "grind", "omega")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib",type=Path,required=True)
    p.add_argument("--lean",required=True)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    rev=subprocess.check_output(["git","-C",str(a.mathlib),"rev-parse","HEAD"],text=True).strip()
    raw=(a.mathlib/SOURCE).read_bytes()
    if rev!=REV or raw!=subprocess.check_output(["git","-C",str(a.mathlib),"show",f"{REV}:{SOURCE}"]):
        raise ValueError("unpinned source")
    source=raw.decode()
    FILES[SOURCE]="transfer"
    rows=select(source,SOURCE)
    gold=run(a.lean,source,rows,{r["id"]:r["chosen"] for r in rows},"source")
    proper=[]
    for r in rows:
        lines=r["chosen"].splitlines()
        proper.extend((r,i,"\n".join(lines[:i])) for i in range(1,len(lines))
                      if lines[i] and not lines[i][0].isspace())
    progress=inspect(a.lean,source,[(r,t) for r,_,t in proper],audit=True)
    first={}
    for (r,i,t),o in zip(proper,progress,strict=True):
        if o["state"]!=gold[r["id"]]["state"]:
            raise ValueError("state drift")
        if o["label"]=="progressed":
            first.setdefault(r["id"],(i,t))
    if len(first)!=len(rows):
        raise ValueError("missing valid prefix")
    cases=[]
    for r in rows:
        for arm,(_,prefix) in (("direct",(0,"skip")),("reference_prefix",first[r["id"]])):
            cases.extend((r,arm,engine,prefix+"\nall_goals "+engine) for engine in ENGINES)
    results=[]
    for i in range(0,len(cases),40):
        batch=cases[i:i+40]
        checked=inspect(a.lean,source,[(r,t) for r,_,_,t in batch],audit=True)
        for (r,arm,engine,_),o in zip(batch,checked,strict=True):
            if o["state"]!=gold[r["id"]]["state"]:
                raise ValueError("state drift")
            results.append(dict(id=r["id"],arm=arm,engine=engine,outcome=o["label"]))
    costs={}
    for arm in ("direct","reference_prefix"):
        won=[r for r in results if r["arm"]==arm and r["outcome"]=="closed"]
        costs[arm]=dict(closed_ids=sorted({r["id"] for r in won}),
                        closed_by_engine={f:sum(r["engine"]==f for r in won) for f in ENGINES})
    a.out.mkdir(parents=True,exist_ok=True)
    summary=dict(source=SOURCE,source_sha256=digest(raw),mathlib_rev=REV,goals=len(rows),
                 comparisons=costs,probes=len(results),proper_prefixes=len(proper))
    write(a.out/"cardinality-oracle-summary.json",summary)
    write(a.out/"cardinality-oracle.json",dict(prefixes=first,results=results))
    print(summary,flush=True)


if __name__=="__main__":
    main()
