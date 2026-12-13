"""Run fixed, reference-free Lean proof attempts on the Erdős warm-up."""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from discovery import recursive as core, run

ROOT=Path(__file__).with_name("erdos")
CONTEXT=(ROOT/"Context.lean").read_text()
TASKS=json.loads((ROOT/"tasks.json").read_text())
TIMEOUT=12
AXIOMS={"propext","Quot.sound","Classical.choice"}
SLATE=(
    ("decide","decide"),
    ("simp","intros; simp_all [zrDigits, zrMixed, zrSums]"),
    ("membership_simp","intros; simp_all [zrSums, List.mem_flatMap, List.mem_map, eq_comm]"),
    ("membership_grind","intros; grind [zrSums, List.mem_flatMap, List.mem_map]"),
    ("induct_simp","intro d; induction d <;> simp_all [zrDigits, Nat.pow_succ, Nat.mul_two]"),
    ("induct_grind","intro d; induction d <;> grind [zrDigits, Nat.pow_succ, List.mem_map, List.mem_append]"),
    ("cases_grind","intro d; cases d <;> grind [zrDigits, Nat.pow_succ, List.mem_map, List.mem_append]"),
    ("omega","intros; omega"),
)


def source(stat,body,name):
    return f"theorem {name} : {stat} := by\n  "+body.replace("\n","\n  ")+"\n"


def accept_output(out,name):
    if re.search(r"\b(?:warning|error):",out):
        return False
    if f"'{name}' does not depend on any axioms" in out:
        return True
    m=re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]",out)
    return bool(m and set(m[1].split(", ")).issubset(AXIOMS))


def check(lean,lean_body,names,extra_timeout=TIMEOUT):
    with tempfile.TemporaryDirectory(prefix="zeta-erdos-") as tmp:
        p=Path(tmp)/"Isolated.lean"
        p.write_text(CONTEXT+"\n"+lean_body+"\n"+"".join(f"#print axioms {n}\n" for n in names))
        try:
            result=subprocess.run([lean,str(p)],cwd=tmp,text=True,capture_output=True,timeout=extra_timeout)
        except subprocess.TimeoutExpired:
            return False,"wall timeout"
        out=result.stdout+result.stderr
        valid=result.returncode==0 and not result.stderr.strip() and all(accept_output(out,n) for n in names)
        reason="accepted" if valid else re.sub(r"[^\n ]*/Isolated\.lean","Isolated.lean",out).strip()[:500]
        return valid,reason or "rejected"


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    lean=shutil.which(a.lean)
    if not lean:
        p.error("Lean executable not found")
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    if not re.search(rf"\bversion {re.escape(run.VERSION)},",version):
        p.error(f"requires Lean {run.VERSION}")
    tests=[("True","trivial",True),("False","sorry",False)]
    for goal,tactic,wanted in tests:
        ok,_=check(lean,source(goal,tactic,"check_canary"),["check_canary"])
        if ok!=wanted:
            raise RuntimeError("proof gate canary disagreed")
    records,proofs=[],{}
    for case in TASKS:
        name="baseline_"+case["id"]
        attempts=[]
        for label,script in SLATE:
            code=source(case["statement"],script,name)
            ok,message=check(lean,code,[name])
            attempts.append({"tactic":label,"accepted":ok,"message":message})
            if ok:
                proofs[name]=code
                break
        if case["tier"]=="negative_control" and ok:
            raise RuntimeError("accepted the false control")
        records.append({**case,"proved":ok,"attempts":attempts})
        print(case["id"],"proved" if ok else "not proved",len(attempts),flush=True)
    body="\n".join(proofs.values())
    if len(proofs)==0 or not check(lean,body,list(proofs),30)[0]:
        raise RuntimeError("combined certificates did not verify")
    a.out.mkdir(parents=True,exist_ok=False)
    cert=core.write(a.out,"Baseline.lean",(CONTEXT+"\n"+body+"\n"+"".join(
        f"#print axioms {n}\n" for n in proofs)).encode())
    # Only definitions and statements, deliberately no reference tactics or result labels.
    prompt_cases=[{"id":x["id"],"statement":x["statement"]} for x in TASKS]
    bundle=core.write(a.out,"prompts.json",core.canonical({"context":CONTEXT,"cases":prompt_cases}))
    tiers={}
    for tier,n in collections.Counter(c["tier"] for c in TASKS).items():
        tiers[tier]={"attempted":n,"proved":sum(x["proved"] for x in records if x["tier"]==tier)}
    core.write(a.out,"run.json",core.canonical({
        "lean":version,"context_hash":hashlib.sha256(CONTEXT.encode()).hexdigest(),
        "fixtures_hash":core.digest((ROOT/"tasks.json").read_bytes()),"budget":{
            "attempt_cap":len(SLATE),"timeout_seconds":TIMEOUT,"heartbeats":150000},
        "policy":SLATE,"cases":records,"by_tier":tiers,"certificate":cert,"prompt_bundle":bundle,
        "full_erdos_statements_executed":0,"trained":False,
    }))


if __name__=="__main__":
    main()
