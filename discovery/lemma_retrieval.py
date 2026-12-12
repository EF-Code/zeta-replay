"""Retrieve core-library equations from elaborated symbols, then check proofs."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from discovery import program_cost as prior
from discovery import recursive as core
from discovery import revise, run

INDEX=Path(__file__).with_name("LemmaIndex.lean").read_text()
CONTEXT=prior.CONTEXT+"""
def reverseCost (n : Nat) : Nat := (List.replicate (n + 3) ()).reverse.length
def appendCost (n : Nat) : Nat :=
  ((List.replicate n ()) ++ (List.replicate (2 * n + 2) ())).length
def mapSumCost (n : Nat) : Nat :=
  ((List.replicate n (n + 1)).map (fun x => x + 2)).sum
"""
TASKS=("rectangleWork","reverseCost","appendCost","mapSumCost","delayedWork")
NEW={"reverseCost","appendCost","mapSumCost"}
WIDTHS=(1,3,8)
ATTEMPT_CAP=len(WIDTHS)
NAME=re.compile(r"(?:List|Nat|Array)\.[A-Za-z_][A-Za-z0-9_'.]*$")


def render(body):
    return CONTEXT+"\n"+body


def exec_lean(lean,body,work):
    file=work/"Job.lean"
    file.write_text(render(body),encoding="utf-8")
    r=subprocess.run([lean,str(file)],cwd=work,text=True,capture_output=True,timeout=30)
    if r.returncode or r.stderr.strip() or re.search(r"\b(?:warning|error):",r.stdout):
        raise RuntimeError(r.stdout+r.stderr)
    return r.stdout


def index(lean,work):
    out=work/"Library.json"
    command=f"\nzeta_export_index {json.dumps(str(out))} for "+", ".join(TASKS)+"\n"
    exec_lean(lean,INDEX+command,work)
    data=json.loads(out.read_text())
    rows=sorted([x for x in data["lemmas"] if NAME.fullmatch(x["name"])],key=lambda x:x["name"])
    if not rows or set(data["queries"])!=set(TASKS):
        raise RuntimeError("index missing required content")
    return rows,data["queries"]


def ordered(rows,symbols):
    query=set(symbols)
    counts=Counter(w for row in rows for w in row["lhs"])
    def score(row):
        lhs=set(row["lhs"])
        common=query&lhs
        # Rare operation matches receive more weight than ubiquitous carrier types.
        op=common-{"Nat","Int"}
        precise=sum(1/(1+counts[s]) for s in sorted(op))
        incompatible=int("Int" in lhs and "Int" not in query)
        return (incompatible,-len(op),-int(row["head"] in query),-precise,
                -int("Nat" in query and "Nat" in lhs),len(lhs-query),row["name"])
    return [x["name"] for x in sorted(rows,key=score)]


def observations(lean,work):
    nums=exec_lean(lean,"".join(f"#eval {name} {n}\n" for name in TASKS for n in range(4)),work).strip().splitlines()
    if len(nums)!=4*len(TASKS) or any(not re.fullmatch("[0-9]+",v) for v in nums):
        raise RuntimeError("unexpected observation output")
    return {name:list(map(int,nums[4*i:4*i+4])) for i,name in enumerate(TASKS)}


def tactic(name,coeffs,lemmas,stamp):
    key=f"proof_{name}_{stamp}"
    hints=prior.UNIFORM+", reverseCost, appendCost, mapSumCost"
    if lemmas:
        if not all(NAME.fullmatch(n) for n in lemmas):
            raise ValueError("invalid retrieved constant")
        hints+=", "+", ".join(lemmas)
    body=(f"theorem {key} (n : Nat) : {name} n = {prior.expr(coeffs)} := by\n"
         f"  induction n with\n  | zero => decide\n"
         f"  | succ n ih => simp only [{hints}] at ih ⊢ <;> omega\n")
    return key,body


def try_policy(lean,name,coeffs,pool,arm,certs):
    trials=[]
    for width in WIDTHS:
        batch=pool[:width]
        key,body=tactic(name,coeffs,batch,f"{arm}_{width}")
        okay=run.check(lean,"",body,[key],render=render)
        trials.append({"lemmas":batch,"accepted":okay})
        if okay:
            certs[key]=body
            break
    if len(trials)>ATTEMPT_CAP:
        raise RuntimeError("proof budget exceeded")
    return {"attempts":trials,"accepted":trials[-1]["accepted"]}


def ablate(lean,name,coeffs,witness,certs):
    # Post-run diagnostic: find a sufficient subset, not globally necessary lemmas.
    kept=list(witness)
    trials=[]
    for i,x in enumerate(witness):
        rest=[s for s in kept if s!=x]
        key,body=tactic(name,coeffs,rest,f"ablate_{i}")
        ok=run.check(lean,"",body,[key],render=render)
        trials.append({"removed":x,"accepted":ok})
        if ok:
            kept=rest
            certs[key]=body
    key,body=tactic(name,coeffs,kept,"ablation_summary")
    if not run.check(lean,"",body,[key],render=render):
        raise RuntimeError("ablation certificate disagreed")
    certs[key]=body
    return {"sufficient_subset":kept,"trials":trials}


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
    with tempfile.TemporaryDirectory(prefix="zeta-index-") as t:
        rows,queries=index(lean,Path(t))
        samples=observations(lean,Path(t))
    report,certs={},{}
    distraction=sorted([v["name"] for v in rows],key=lambda n:core.digest(n.encode()))
    for name in TASKS:
        coeffs=revise.differences(samples[name][:3])
        if prior.predictions(coeffs,3)!=samples[name][3] or any(c<0 for c in coeffs):
            raise RuntimeError("candidate violates the frozen observation screen")
        key,body=tactic(name,coeffs,[],"baseline")
        baseline=run.check(lean,"",body,[key],render=render)
        if baseline:
            certs[key]=body
        picked=ordered(rows,queries[name])
        controls=[x for x in distraction if x not in picked[:max(WIDTHS)]]
        target=try_policy(lean,name,coeffs,picked,"retrieval",certs)
        control=try_policy(lean,name,coeffs,controls,"control",certs)
        outcome={"new_case":name in NEW,"samples":samples[name],
                 "statement":f"{name} n = {prior.expr(coeffs)}","query_symbols":queries[name],
                 "baseline":baseline,"retrieval":target,"unrelated_control":control}
        if target["accepted"]:
            outcome["diagnostic"]=ablate(lean,name,coeffs,target["attempts"][-1]["lemmas"],certs)
        report[name]=outcome
        print(name,baseline,target["accepted"],control["accepted"],
              picked[:max(WIDTHS)],flush=True)
    if any(report["delayedWork"][k]["accepted"] for k in ("retrieval","unrelated_control")):
        raise RuntimeError("false control passed the kernel")
    late,refutation=prior.counter("delayedWork",(0,2),8,"retrieval_negative")
    certs[late]=refutation
    if not run.check(lean,"","\n".join(certs.values()),list(certs),render=render):
        raise RuntimeError("combined certification failed")
    a.out.mkdir(parents=True,exist_ok=False)
    ref=core.write(a.out,"Certificates.lean",render("\n".join(certs.values())+"\n"+"".join(
        f"#print axioms {name}\n" for name in certs)).encode())
    core.write(a.out,"run.json",core.canonical({
        "lean":version,"equations_indexed":len(rows),"index_sha256":core.digest(core.canonical(rows)),
        "attempt_cap_per_arm":ATTEMPT_CAP,"prompt_source":"elaborated definition constants; no reference proofs",
        "widths":WIDTHS,"results":report,"certificate":ref,"trained":False,
    }))


if __name__=="__main__":
    main()
