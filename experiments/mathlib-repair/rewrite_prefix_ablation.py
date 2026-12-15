"""Ablate trusted reference rewrites, not model-visible retrieval candidates."""
import argparse
import itertools
import json
from pathlib import Path
import re
import subprocess

from mine import FILES, REV, select
from structural_choices import RESIDUAL
from typed_choices import inspect, write


def fragments(line):
    m=re.fullmatch(r"rw \[(.*)\]",line)
    if m is None or any(t in m[1] for t in ('"', '--', '/-')):
        return []
    tokens=[]
    stack=[]
    content=m[1]
    opening={"(":")","[":"]","{":"}","⟨":"⟩","⦃":"⦄","«":"»"}
    offset=0
    for i,c in enumerate(content):
        if stack and c==stack[-1]:
            stack.pop()
        elif c in opening:
            stack.append(opening[c])
        elif c in opening.values():
            raise ValueError("unbalanced rewrite list")
        elif c=="," and not stack:
            tokens.append(content[offset:i].strip())
            offset=i+1
    if stack:
        raise ValueError("unbalanced rewrite list")
    return tokens+[content[offset:].strip()]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("mathlib","prefix_results","out"):
        p.add_argument("--"+k.replace("_","-"),type=Path,required=True)
    p.add_argument("--lean",required=True)
    a=p.parse_args()
    if subprocess.check_output(["git","-C",str(a.mathlib),"rev-parse","HEAD"],text=True).strip()!=REV:
        raise ValueError("unpinned Mathlib revision")
    gold=json.loads(a.prefix_results.read_bytes())
    result=[]
    for family in dict.fromkeys(r["family"] for r in gold):
        raw=(a.mathlib/family).read_bytes()
        if raw!=subprocess.check_output(["git","-C",str(a.mathlib),"show",f"{REV}:{family}"]):
            raise ValueError("dirty source")
        source=raw.decode()
        FILES[family]="rewrite_ablation"
        refs={r["id"]:r for r in select(source,family,5)}
        cases=[]
        for row in gold:
            if row["family"]!=family or not row["prefixes"]:
                continue
            r=refs[row["id"]]
            first=row["prefixes"][0]
            if first["lines"]!=1:
                continue
            actual=r["chosen"].splitlines()[0]
            if actual!=first["text"]:
                raise ValueError("pinned reference mismatch")
            parts=fragments(actual)
            if len(parts) not in (2,3):
                continue
            # Order-preserving subsequences only. The complete sequence is a control.
            subsets=[s for j in range(1,len(parts)+1) for s in itertools.combinations(range(len(parts)),j)]
            cases.extend((r,row,parts,s) for s in subsets)
        if not cases:
            continue
        obs=inspect(a.lean,source,[(r,"rw ["+", ".join(parts[j] for j in s)+"]\n"+RESIDUAL)
                                  for r,_,parts,s in cases],audit=True)
        group={}
        for (r,row,parts,s),x in zip(cases,obs,strict=True):
            g=group.setdefault(r["id"],dict(id=r["id"],family=family,direct=row["direct"],parts=parts,
                                             reference_closed=row["prefixes"][0]["closed"],trials=[]))
            complete=len(s)==len(parts)
            closed=x["label"]=="closed"
            if complete and closed!=g["reference_closed"]:
                raise ValueError("full sequence did not reproduce")
            g["trials"].append(dict(indices=s,outcome=x["label"],closed=closed))
        result.extend(group.values())
    rescued=[r for r in result if not r["direct"] and r["reference_closed"]]
    minimum={}
    for r in rescued:
        n=min(len(x["indices"]) for x in r["trials"] if x["closed"])
        minimum[str(n)]=minimum.get(str(n),0)+1
    summary=dict(mathlib_rev=REV,goals=len(result),reference_rescues=len(rescued),
                 minimum_rewrites_for_rescues=minimum,total_probes=sum(len(r["trials"]) for r in result))
    a.out.mkdir(parents=True,exist_ok=True)
    write(a.out/"rewrite-prefix-ablation.json",result)
    write(a.out/"rewrite-prefix-ablation-summary.json",summary)
    print(summary,flush=True)


if __name__=="__main__":
    main()
