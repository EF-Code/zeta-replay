"""Cross-domain check for the frozen counterexample-guided degree-two proposer."""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from discovery import recursive as core
from discovery import revise, run

FROZEN="24e960dd4a32617ad962b7f8df7621131be1a10a37c680e8fc48dcd8f60c36a2"
CASES=("constantWork","oddWork","strideWork","rectangleWork","squareWork","delayedWork")
LATER=(4,7,8,13)
CONTEXT="""
import Lean

set_option linter.unusedSimpArgs false

def costPairs : Nat → Nat
  | 0 => 0
  | n + 1 => costPairs n + n

def constantWork : Nat → Nat
  | 0 => 0
  | n + 1 => constantWork n + 5

def oddWork : Nat → Nat
  | 0 => 0
  | n + 1 => oddWork n + (2 * n + 1)

def strideWork : Nat → Nat
  | 0 => 0
  | n + 1 => strideWork n + (List.replicate (3 * n + 2) ()).length + 1

def rectangleWork (n : Nat) : Nat := (List.replicate n (n + 2)).sum

def squareWork : Nat → Nat
  | 0 => 0
  | n + 1 => squareWork n + n * n

def delayedWork (n : Nat) : Nat := 2 * n + (if n < 8 then 0 else 1)
"""
# Same induction template for all tasks. No list-sum lemma in this search space.
UNIFORM=("constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, "
         "costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add")
# This reference is never made available to the candidate prover.
REFERENCE="""
theorem reference_replicate_sum (m v : Nat) : (List.replicate m v).sum = m * v := by
  induction m with
  | zero => simp
  | succ m ih => simp only [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul] <;> omega
"""


def render(body):
    return CONTEXT+"\n"+body


def predictions(coeffs,n):
    return sum(c*math.comb(n,j) for j,c in enumerate(coeffs))


def expr(coeffs,arg="n"):
    terms=[]
    for j,c in enumerate(coeffs):
        if not c:
            continue
        base=("1",arg,f"(costPairs {arg})")[j]
        terms.append(str(c) if j==0 else base if c==1 else f"{c} * {base}")
    return " + ".join(terms) or "0"


def oracle(lean,counts):
    layout=[(name,n) for name in CASES for n in counts]
    code=render("".join(f"#eval {name} {n}\n" for name,n in layout))
    with tempfile.TemporaryDirectory(prefix="zeta-cost-") as t:
        path=Path(t)/"Observations.lean"
        path.write_text(code)
        p=subprocess.run([lean,str(path)],cwd=t,capture_output=True,text=True,timeout=30)
    rows=p.stdout.strip().splitlines()
    if p.returncode or p.stderr.strip() or len(rows)!=len(layout) or any(
        not re.fullmatch(r"[0-9]+",v) for v in rows
    ):
        raise RuntimeError(f"Lean observations failed: {p.stdout}\n{p.stderr}")
    return {name:{n:int(v) for (f,n),v in zip(layout,rows,strict=True) if f==name}
            for name in CASES}


def counter(name, coeffs, n, suffix):
    return (f"{name}_{suffix}",f"theorem {name}_{suffix} : ¬ ({name} {n} = {expr(coeffs,str(n))}) := by decide\n")


def proposition(name,coeffs):
    return f"{name} n = {expr(coeffs)}"


def induction(name,coeffs):
    return (f"theorem {name}_candidate (n : Nat) : {proposition(name,coeffs)} := by\n"
            f"  induction n with\n  | zero => decide\n"
            f"  | succ n ih => simp only [{UNIFORM}] at ih ⊢ <;> omega\n")


def freeze_candidate(lean,name,values,proofs):
    current=revise.differences([values[0],values[1]])
    steps=[]
    next_n=next((n for n in (2,3) if predictions(current,n)!=values[n]),None)
    if next_n is not None:
        key,code=counter(name,current,next_n,"linear_refuted")
        if not run.check(lean,"",code,[key],render=render):
            raise RuntimeError("linear counterexample did not verify")
        proofs[key]=code
        steps.append({"type":"refutation","n":next_n,"predicted":predictions(current,next_n),"observed":values[next_n]})
        current=revise.differences([values[i] for i in (0,1,2)])
    bad=next((n for n in range(4) if predictions(current,n)!=values[n]),None)
    if any(x<0 for x in current):
        return {"status":"outside_natural_grammar","steps":steps,"coefficients":current}
    if bad is not None:
        key,code=counter(name,current,bad,"revised_refuted")
        if not run.check(lean,"",code,[key],render=render):
            raise RuntimeError("revised counterexample did not verify")
        proofs[key]=code
        steps.append({"type":"refutation","n":bad,"predicted":predictions(current,bad),"observed":values[bad]})
        return {"status":"refuted_in_synthesis","steps":steps,"coefficients":current}
    code=induction(name,current)
    key=f"{name}_candidate"
    checked=run.check(lean,"",code,[key],render=render)
    if checked:
        proofs[key]=code
    steps.append({"type":"universal_proof","accepted":checked})
    if len(steps)>2:
        raise RuntimeError("over adjudication budget")
    return {"status":"proved" if checked else "unproved_by_uniform_template",
            "steps":steps,"coefficients":current,"statement":proposition(name,current)}


def rectangle_diagnostic(coeffs):
    return (REFERENCE+f"theorem rectangle_reference (n : Nat) : {proposition('rectangleWork',coeffs)} := by\n"
            "  rw [rectangleWork, reference_replicate_sum]\n"
            "  induction n with\n  | zero => decide\n"
            "  | succ n ih => simp only [costPairs, Nat.succ_mul, Nat.mul_succ, "
            "Nat.add_mul, Nat.mul_add] at ih ⊢ <;> omega\n")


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
    if core.digest(Path(revise.__file__).read_bytes()) != FROZEN:
        raise ValueError("finite-difference proposer differs from the prior commit")
    known=oracle(lean,range(4))
    certificates={}
    outcomes={name:freeze_candidate(lean,name,known[name],certificates) for name in CASES}
    # Reserved sample evaluations enter only after the candidate statuses are frozen.
    confirm=oracle(lean,LATER)
    for name,c in outcomes.items():
        c["observations"]=known[name]
        c["later_observations"]=confirm[name]
        c["later_mismatches"]=[{"n":n,"actual":v,"prediction":predictions(c["coefficients"],n)}
                               for n,v in confirm[name].items() if v!=predictions(c["coefficients"],n)]
        if c["status"]=="proved" and c["later_mismatches"]:
            raise RuntimeError("Lean universal result conflicted with a later observation")
        if c["status"]=="unproved_by_uniform_template" and c["later_mismatches"]:
            n=c["later_mismatches"][0]["n"]
            key,code=counter(name,c["coefficients"],n,"late_refutation")
            if not run.check(lean,"",code,[key],render=render):
                raise RuntimeError("late counterexample did not verify")
            certificates[key]=code
            c["diagnostic"]="Lean-refuted outside the synthesis window"
    rect=outcomes["rectangleWork"]
    if rect["status"]=="unproved_by_uniform_template" and not rect["later_mismatches"]:
        code=rectangle_diagnostic(rect["coefficients"])
        if not run.check(lean,"",code,["rectangle_reference"],render=render):
            raise RuntimeError("independent rectangle diagnostic did not verify")
        certificates["rectangle_reference"]=code
        rect["diagnostic"]="Independent proof succeeds with the replicate-sum lemma"
    # Verify the actual observed values in the kernel too, not only by #eval.
    obs="".join(f"theorem observed_{name}_{n} : {name} {n} = {v} := by decide\n"
                for bank in (known,confirm) for name,values in bank.items() for n,v in values.items())
    names=list(certificates)+[f"observed_{name}_{n}" for name in CASES for n in (*range(4),*LATER)]
    body="\n".join(certificates.values())+"\n"+obs
    if not run.check(lean,"",body,names,render=render):
        raise RuntimeError("combined certificate failed")
    a.out.mkdir(parents=True,exist_ok=False)
    ref=core.write(a.out,"Certificates.lean",render(body+"".join(
        f"#print axioms {name}\n" for name in names)).encode())
    core.write(a.out,"run.json",core.canonical({
        "lean":version,"frozen_reviser_sha256":FROZEN,"synthesis_inputs":[0,1,2,3],
        "reserved_inputs":LATER,"adjudication_budget":2,"outcomes":outcomes,
        "certificate":ref,"trained":False,
    }))
    for name,x in outcomes.items():
        print(name,x["status"],x["coefficients"],x.get("diagnostic",""),flush=True)


if __name__=="__main__":
    main()
