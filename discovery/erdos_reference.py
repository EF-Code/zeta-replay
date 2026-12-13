"""Verify the complete warm-up problem set against separately held references."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import shutil
import subprocess

from discovery import erdos_bench as bench
from discovery import recursive as core, run


def manifest():
    body=(bench.ROOT/"ReferenceBody.lean").read_text()
    names=[]
    for row in bench.TASKS:
        stat=row["statement"]
        if row["tier"]=="negative_control":
            stat=f"¬ ({stat})"
        name="exact_statement_"+row["id"]
        body+=f"\ntheorem {name} : {stat} := ref_{row['id']}\n"
        names.append(name)
    return body,names


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    p.add_argument("--out",required=True,type=Path)
    a=p.parse_args()
    lean=shutil.which(a.lean)
    if not lean:
        p.error("Lean executable not found")
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    if not re.search(rf"\bversion {re.escape(run.VERSION)},",version):
        p.error(f"requires Lean {run.VERSION}")
    body,names=manifest()
    okay,details=bench.check(lean,body,names,30)
    if not okay:
        raise RuntimeError("reference failed: "+details)
    a.out.mkdir(parents=True,exist_ok=False)
    certificate=(bench.CONTEXT+"\n"+body+"\n"+"".join(f"#print axioms {name}\n" for name in names)).encode()
    ref=core.write(a.out,"Reference.lean",certificate)
    core.write(a.out,"truth-audit.json",core.canonical({
        "lean":version,"exact_statements_checked":names,
        "true_goals":sum(r["tier"]!="negative_control" for r in bench.TASKS),
        "refuted_controls":sum(r["tier"]=="negative_control" for r in bench.TASKS),
        "certificate":ref,
    }))
    print(f"checked {len(names)} exact truth labels")


if __name__=="__main__":
    main()
