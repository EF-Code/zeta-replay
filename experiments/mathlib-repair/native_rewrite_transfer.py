"""Use Lean's native rewrite search as a non-oracle composition baseline."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

from head_gate_transfer import MODULES
from mine import FILES, REV, digest, run, select
from structural_choices import RESIDUAL
from typed_choices import inspect, write

# The same native tactic is reapplied to the changed state. One main
# goal per step, no branching and no reference lemma names.
CHAINS = {depth:"\n".join(["skip"]+["try rw?"]*depth) for depth in range(4)}


def family(a,f):
    raw=(a.mathlib/f).read_bytes()
    if raw!=subprocess.check_output(["git","-C",str(a.mathlib),"show",f"{REV}:{f}"]):
        raise ValueError("dirty source")
    source=raw.decode()
    rows=select(source,f,5)
    if not rows:
        raise ValueError("empty fresh source")
    gold=run(a.lean,source,rows,{r["id"]:r["chosen"] for r in rows},"source")
    cases=[(r,d) for r in rows for d in CHAINS]
    starts=inspect(a.lean,source,[(r,CHAINS[d]) for r,d in cases],audit=True,details=True)
    finished=inspect(a.lean,source,[(r,CHAINS[d]+"\n"+RESIDUAL) for r,d in cases],audit=True,details=True)
    data=[]
    for (r,d),x,y in zip(cases,starts,finished,strict=True):
        if gold[r["id"]]["state"]!=x["state"] or x["state"]!=y["state"]:
            raise ValueError("state drift")
        data.append(dict(id=r["id"],family=f,line=r["line"],depth=d,
                         prefix=x["label"],after_solver=y["label"],notes=x["infos"],
                         errors=x["errors"]+y["errors"]))
    return f,digest(raw),data


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib",type=Path,required=True)
    p.add_argument("--lean",required=True)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    if subprocess.check_output(["git","-C",str(a.mathlib),"rev-parse","HEAD"],text=True).strip()!=REV:
        raise ValueError("unpinned Mathlib revision")
    files=[f"Mathlib/Data/Finset/{m}.lean" for m in MODULES]
    FILES.update(dict.fromkeys(files,"native_rewrite_diagnostic"))
    data=[]
    sources={}
    with ThreadPoolExecutor(2) as ex:
        for path,sha,rows in ex.map(lambda f:family(a,f),files):
            data.extend(rows)
            sources[path]=sha
    summary=dict(goals=len(data)//len(CHAINS),mathlib_rev=REV,source_sha256=sources,
                 depths={d:dict(prefix=dict(Counter(x["prefix"] for x in data if x["depth"]==d)),
                                after_solver=dict(Counter(x["after_solver"] for x in data if x["depth"]==d)),
                                closed_ids=[x["id"] for x in data if x["depth"]==d and x["after_solver"]=="closed"])
                         for d in CHAINS})
    a.out.mkdir(parents=True,exist_ok=True)
    write(a.out/"native-rewrite-transfer.json",data)
    write(a.out/"native-rewrite-transfer-summary.json",summary)
    print(summary,flush=True)


if __name__=="__main__":
    main()
