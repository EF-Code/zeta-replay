"""Measure how much supplying a proper Mathlib proof prefix helps."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

from head_gate_transfer import MODULES
from mine import FILES, REV, run, select
from structural_choices import RESIDUAL
from typed_choices import inspect, write


def run_family(a,f):
    raw=(a.mathlib/f).read_bytes()
    if raw!=subprocess.check_output(["git","-C",str(a.mathlib),"show",f"{REV}:{f}"]):
        raise ValueError("dirty source: "+f)
    source=raw.decode()
    rows=select(source,f,5)
    positive=run(a.lean,source,rows,{r["id"]:r["chosen"] for r in rows},"source")
    seeds=[]
    for r in rows:
        lines=r["chosen"].splitlines()
        seeds.extend((r,n,"\n".join(lines[:n])) for n in range(1,len(lines))
                     if lines[n] and not lines[n][0].isspace())
    prefixes=inspect(a.lean,source,[(r,t) for r,_,t in seeds],audit=True)
    applicable=[(r,n,t) for (r,n,t),v in zip(seeds,prefixes,strict=True)
                if v["label"]=="progressed"]
    merged=[(r,None,"skip") for r in rows]+applicable
    trials=inspect(a.lean,source,[(r,t+"\n"+RESIDUAL) for r,_,t in merged],audit=True)
    grouped={r["id"]:dict(id=r["id"],family=f,line=r["line"],prefixes=[],direct=False) for r in rows}
    for (r,n,t),o in zip(merged,trials,strict=True):
        rr=grouped[r["id"]]
        if o["state"]!=positive[r["id"]]["state"]:
            raise ValueError("goal state drift: "+r["id"])
        if n is None:
            rr["direct"]=o["label"]=="closed"
        else:
            rr["prefixes"].append(dict(lines=n,text=t,closed=o["label"]=="closed"))
    return list(grouped.values())


def metrics(rows):
    direct={r["id"] for r in rows if r["direct"]}
    first={r["id"] for r in rows if r["prefixes"] and r["prefixes"][0]["closed"]}
    best={r["id"] for r in rows if any(z["closed"] for z in r["prefixes"])}
    return dict(goals=len(rows),goals_with_valid_prefix=sum(bool(r["prefixes"]) for r in rows),
                prefixes_tested=sum(len(r["prefixes"]) for r in rows),direct_closes=len(direct),
                first_prefix_closes=len(first),any_prefix_closes=len(best),
                first_prefix_rescue_ids=sorted(first-direct),any_prefix_rescue_ids=sorted(best-direct))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib",type=Path,required=True)
    p.add_argument("--lean",required=True)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    if subprocess.check_output(["git","-C",str(a.mathlib),"rev-parse","HEAD"],text=True).strip()!=REV:
        raise ValueError("unpinned Mathlib revision")
    files=[f"Mathlib/Data/Finset/{m}.lean" for m in MODULES]
    FILES.update(dict.fromkeys(files,"prefix_transfer_oracle"))
    all_rows=[]
    with ThreadPoolExecutor(2) as ex:
        for rows in ex.map(lambda f:run_family(a,f),files):
            all_rows.extend(rows)
    summary=metrics(all_rows)|dict(mathlib_rev=REV,by_family={
        f:metrics([r for r in all_rows if r["family"]==f]) for f in files})
    a.out.mkdir(parents=True,exist_ok=True)
    write(a.out/"prefix-transfer.json",all_rows)
    write(a.out/"prefix-transfer-summary.json",summary)
    print(summary,flush=True)


if __name__=="__main__":
    main()
