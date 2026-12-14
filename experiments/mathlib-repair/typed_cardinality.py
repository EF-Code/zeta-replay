"""Contrast scoped type-symbol retrieval with the failed surface router."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

from mine import FILES, REV, select
from structural_choices import RESIDUAL
from typed_choices import inspect, write

TAG="zr-retrieval top="


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("mathlib","results","out"):
        p.add_argument("--"+n,type=Path,required=True)
    p.add_argument("--lean",required=True)
    p.add_argument("--action",choices=("apply","rewrite"),default="apply")
    a=p.parse_args()
    if subprocess.check_output(["git","-C",str(a.mathlib),"rev-parse","HEAD"],text=True).strip()!=REV:
        raise ValueError("wrong Mathlib pin")
    data=json.loads(a.results.read_bytes())
    logged=[]
    for f in dict.fromkeys(r["family"] for r in data):
        raw=(a.mathlib/f).read_bytes()
        if raw!=subprocess.check_output(["git","-C",str(a.mathlib),"show",f"{REV}:{f}"]):
            raise ValueError("dirty Mathlib file")
        base=raw.decode()
        FILES[f]="type_audit"
        refs={r["id"]:r for r in select(base,f,500)}
        cohort=[r for r in data if r["family"]==f]
        # Add the experiment's tactic library, never the target Mathlib module.
        i=base.index("\nmodule\n")+len("\nmodule\n")
        source=base[:i]+"\nimport PremiseRank\n"+base[i:]
        rr={r["id"]:refs[r["id"]]|dict(anchor=refs[r["id"]]["anchor"]+2) for r in cohort}
        ranked=inspect(a.lean,source,[(rr[r["id"]],"zr_rank_report") for r in cohort],details=True)
        for row,ret in zip(cohort,ranked,strict=True):
            if ret["state"]!=row["state"]:
                raise ValueError("extra import changed local proof state")
            values=[x[len(TAG):] for x in ret["infos"] if x.startswith(TAG)]
            # Unquoted and quoted lists are both supported; never execute non-identifiers.
            names=(re.findall(r"[\w.']+", values[0])[:5] if len(values)==1 else [])
            if not names and not ret["errors"]:
                raise ValueError("missing rank report")
            names=[n for n in names if n and not n.startswith(("ZetaReplay.","_private.","zrProbe"))]
            actions=["skip"]
            for n in names:
                if a.action=="apply":
                    actions.append("apply "+n)
                else:
                    actions.extend(["rw ["+n+"]", "rw [← "+n+"]"])
            raw_cases=[(rr[row["id"]],"intros\n"+t) for t in actions]
            early=inspect(a.lean,source,raw_cases,audit=True)
            final=inspect(a.lean,source,[(r,t+"\n"+RESIDUAL) for r,t in raw_cases],audit=True)
            options=[]
            control=early[0]
            for t,x,y in zip(actions,early,final,strict=True):
                if x["state"]!=row["state"] or y["state"]!=row["state"]:
                    raise ValueError("state drift")
                applied=x["label"]
                if applied=="progressed" and x["residual"]==control["residual"]:
                    applied="unchanged"
                options.append(dict(tactic=t,application=applied,outcome=y["label"]))
            logged.append(dict(id=row["id"],family=f,state=row["state"],rank_info=ret["infos"],
                               rank_errors=ret["errors"],options=options))
    summary=dict(goals=len(logged),mathlib_rev=REV,
                 with_ranked_choices=sum(len(r["options"])>1 for r in logged),
                 direct_closes=sum(r["options"][0]["outcome"]=="closed" for r in logged),
                 top_1_closes=sum(len(r["options"])>1 and r["options"][1]["outcome"]=="closed" for r in logged),
                 any_routed_progress=sum(any(x["application"] in {"closed","progressed"} for x in r["options"][1:]) for r in logged),
                 oracle_closes=sum(any(x["outcome"]=="closed" for x in r["options"]) for r in logged),
                 applications=dict(Counter(x["application"] for r in logged for x in r["options"][1:])))
    a.out.mkdir(parents=True,exist_ok=True)
    stem="typed-cardinality" if a.action=="apply" else "typed-cardinality-rewrite"
    write(a.out/(stem+".json"),logged)
    write(a.out/(stem+"-summary.json"),summary)
    print(summary,flush=True)


if __name__=="__main__":
    main()
