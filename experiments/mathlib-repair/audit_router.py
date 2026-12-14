"""Diagnose rejection of Finset route candidates by checking name scope."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

from mine import FILES, REV, select
from scoped_cardinality import pool
from typed_choices import inspect, write


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("mathlib","results","out"):
        p.add_argument("--"+n,type=Path,required=True)
    p.add_argument("--lean",required=True)
    a=p.parse_args()
    if subprocess.check_output(["git","-C",str(a.mathlib),"rev-parse","HEAD"],text=True).strip()!=REV:
        raise ValueError("unexpected Mathlib pin")
    rows=json.loads(a.results.read_bytes())
    out=[]
    for f in dict.fromkeys(r["family"] for r in rows):
        raw=(a.mathlib/f).read_bytes()
        if raw!=subprocess.check_output(["git","-C",str(a.mathlib),"show",f"{REV}:{f}"]):
            raise ValueError("dirty source")
        source=raw.decode()
        FILES[f]="audit"
        refs={r["id"]:r for r in select(source,f,500)}
        cases=[(r,t) for r in rows if r["family"]==f for t in pool(r["state"])]
        # 'have' checks name resolution independently without requiring the lemma to unify.
        scope_cases=[]
        for r,t in cases:
            decl,=re.findall(r"Finset\.[A-Za-z0-9_']+",t)
            scope_cases.append((refs[r["id"]],"have nzetaProbeAlias := @"+decl))
        scope=inspect(a.lean,source,scope_cases,details=True)
        checked=inspect(a.lean,source,[(refs[r["id"]],t) for r,t in cases],details=True)
        for (r,t),access,outcome in zip(cases,scope,checked,strict=True):
            if access["state"] != r["state"] or outcome["state"] != r["state"]:
                raise ValueError("state drift")
            if access["label"]=="rejected":
                reason=("unavailable_lemma" if any("unknown" in e["data"].lower() for e in access["errors"])
                        else "other_scope_error")
            elif outcome["label"]=="rejected":
                reason="in_scope_but_inapplicable"
            else:
                reason=outcome["label"]
            out.append(dict(id=r["id"],tactic=t,classification=reason,scope_errors=access["errors"],
                            application_errors=outcome["errors"]))
    summary=dict(mathlib_rev=REV,goals=len(rows),candidates=len(out),by_class=dict(
        Counter(x["classification"] for x in out)))
    a.out.mkdir(parents=True,exist_ok=True)
    write(a.out/"router-audit.json",out)
    write(a.out/"router-audit-summary.json",summary)
    print(summary,flush=True)


if __name__=="__main__":
    main()
