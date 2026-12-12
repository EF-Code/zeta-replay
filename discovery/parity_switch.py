"""Compare counterexample-triggered parity grammar with starting in that grammar."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from discovery import program_cost as p
from discovery import recursive as core
from discovery import revise, run

TASKS=("oddCount","oddWeight","evenWeight","plainCharge","thirdFee")
CONTEXT="""
import Lean
set_option linter.unusedSimpArgs false

def costPairs : Nat → Nat
  | 0 => 0
  | n + 1 => costPairs n + n

-- Scan the indices 0 through n-1; add one for each odd index.
def oddCount : Nat → Nat
  | 0 => 0
  | n + 1 => oddCount n + n % 2

def oddWeight : Nat → Nat
  | 0 => 0
  | n + 1 => oddWeight n + n * (n % 2)

def evenWeight : Nat → Nat
  | 0 => 0
  | n + 1 => evenWeight n + n * (1 - n % 2)

def plainCharge : Nat → Nat
  | 0 => 0
  | n + 1 => plainCharge n + 2 * n + 3

def thirdFee (n : Nat) : Nat := n * n + n / 3
"""
REDUCTIONS=("costPairs, Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.mul_one, "
            "Nat.zero_mul, Nat.one_mul, Nat.sub_self, Nat.sub_zero, Nat.mul_succ, true_and, and_true")


class Reads:
    def __init__(self, bank):
        self.bank=bank
        self.used={}
    def __call__(self,n):
        self.used[n]=self.bank[n]
        return self.used[n]


def render(body):
    return CONTEXT+"\n"+body


def oracle(lean):
    with tempfile.TemporaryDirectory(prefix="zeta-parity-") as d:
        path=Path(d)/"Samples.lean"
        path.write_text(render("".join(f"#eval {name} {n}\n" for name in TASKS for n in range(8))))
        result=subprocess.run([lean,str(path)],cwd=d,text=True,capture_output=True,timeout=30)
    raw=result.stdout.strip().splitlines()
    if result.returncode or result.stderr.strip() or len(raw)!=8*len(TASKS) or any(
        not re.fullmatch("[0-9]+",x) for x in raw
    ):
        raise RuntimeError(result.stdout+result.stderr)
    return {f:tuple(map(int,raw[i*8:i*8+8])) for i,f in enumerate(TASKS)}


def fit(observe):
    return tuple(revise.differences([observe(r+2*k) for k in range(3)]) for r in (0,1))


def parity_expr(coeffs,arg="n"):
    index=f"({arg} / 2)"
    even,odd=(p.expr(poly,index) for poly in coeffs)
    return even if even==odd else f"if {arg} % 2 = 0 then {even} else {odd}"


def plain_proof(name,coeffs,key):
    return (f"theorem {key} (n : Nat) : {name} n = {p.expr(coeffs)} := by\n"
            "  induction n with\n  | zero => decide\n"
            f"  | succ n ih => simp only [{name}, {REDUCTIONS}] at ih ⊢ <;> omega\n")


def parity_proof(name,coeffs,key):
    even,odd=(p.expr(poly,"k") for poly in coeffs)
    # The paired induction template is uniform; numerical coefficients are inserted.
    pair=key+"_paired"
    s=f"""theorem {pair} (k : Nat) :
    {name} (2 * k) = {even} ∧ {name} (2 * k + 1) = {odd} := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have se : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [se]
    simp only [{name}, he, ho, h0, h1, h2, {REDUCTIONS}] <;> omega

theorem {key} (n : Nat) : {name} n = {parity_expr(coeffs)} := by
  have hm : n % 2 < 2 := Nat.mod_lt n (by decide)
  by_cases h : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    simpa only [ite_eq_left h] using (congrArg {name} he).trans ({pair} (n / 2)).1
  · have ho : n = 2 * (n / 2) + 1 := by omega
    simpa only [ite_eq_right h] using (congrArg {name} ho).trans ({pair} (n / 2)).2
"""
    return s


def check_counter(lean,name,n,rhs,key,certs):
    code=f"theorem {key} : ¬ ({name} {n} = ({rhs})) := by decide\n"
    if not run.check(lean,"",code,[key],render=render):
        raise RuntimeError(f"counterexample was not verified: {key}")
    certs[key]=code


def evaluate(lean,name,bank,policy,certs):
    observe=Reads(bank)
    trace=[]
    if policy=="switch":
        values=revise.differences([observe(n) for n in range(3)])
        if min(values)<0:
            raise RuntimeError("plain fit outside natural grammar before a checked witness")
        mismatch=None
        for n in range(3,6):
            wanted=p.predictions(values,n)
            actual=observe(n)
            if wanted!=actual:
                mismatch=(n,wanted,actual)
                break
        if mismatch is None:
            key=f"{policy}_{name}_plain"
            body=plain_proof(name,values,key)
            ok=run.check(lean,"",body,[key],render=render)
            if ok:
                certs[key]=body
            return {"proved":ok,"grammar":"plain","coefficients":values,
                    "observations":observe.used,"checks":[{"universal":ok}]}
        n,wanted,actual=mismatch
        check_counter(lean,name,n,p.expr(values,str(n)),f"{policy}_{name}_plain_refuted",certs)
        trace.append({"refuted":"plain","n":n,"predicted":wanted,"actual":actual})
    coeffs=fit(observe)
    if any(c<0 for row in coeffs for c in row):
        return {"proved":False,"grammar":"parity","reason":"natural coefficients exhausted",
                "coefficients":coeffs,"observations":observe.used,"checks":trace}
    for n in (6,7):
        wanted=p.predictions(coeffs[n%2],n//2)
        actual=observe(n)
        if wanted!=actual:
            check_counter(lean,name,n,parity_expr(coeffs,str(n)),f"{policy}_{name}_parity_refuted",certs)
            trace.append({"refuted":"parity","n":n,"predicted":wanted,"actual":actual})
            return {"proved":False,"grammar":"parity","reason":"refuted",
                    "coefficients":coeffs,"observations":observe.used,"checks":trace}
    key=f"{policy}_{name}_parity"
    body=parity_proof(name,coeffs,key)
    ok=run.check(lean,"",body,[key],render=render)
    if ok:
        certs[key]=body
    trace.append({"universal":ok})
    return {"proved":ok,"grammar":"parity","coefficients":coeffs,
            "observations":observe.used,"checks":trace}


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean",default="lean")
    cli.add_argument("--out",type=Path,required=True)
    a=cli.parse_args()
    lean=shutil.which(a.lean)
    if not lean:
        cli.error("Lean executable not found")
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    if not re.search(rf"\bversion {re.escape(run.VERSION)},",version):
        cli.error(f"requires Lean {run.VERSION}")
    bank=oracle(lean)
    certs,report={},{}
    for policy in ("switch","wide"):
        rows={name:evaluate(lean,name,bank[name],policy,certs) for name in TASKS}
        if any(len(row["checks"])>2 or len(row["observations"])>8 for row in rows.values()):
            raise RuntimeError("evaluation budget exceeded")
        report[policy]={"proved":sum(v["proved"] for v in rows.values()),
                        "checks":sum(len(v["checks"]) for v in rows.values()),
                        "observations":sum(len(v["observations"]) for v in rows.values()),"tasks":rows}
        print(policy,{k:(v["proved"],v["grammar"],len(v["observations"]),v.get("reason"))
                       for k,v in rows.items()},flush=True)
    obs="".join(f"theorem seen_{name}_{n} : {name} {n} = {v} := by decide\n"
                for name,values in bank.items() for n,v in enumerate(values))
    names=list(certs)+[f"seen_{name}_{n}" for name in TASKS for n in range(8)]
    body="\n".join(certs.values())+"\n"+obs
    if not run.check(lean,"",body,names,render=render):
        raise RuntimeError("combined certificate failed")
    a.out.mkdir(parents=True,exist_ok=False)
    ref=core.write(a.out,"Certificates.lean",render(body+"".join(
        f"#print axioms {name}\n" for name in names)).encode())
    core.write(a.out,"run.json",core.canonical({
        "lean":version,"max_checks_per_task":2,"max_observations_per_task":8,
        "reviser_sha256":core.digest(Path(revise.__file__).read_bytes()),"arms":report,
        "certificate":ref,"trained":False,
    }))


if __name__=="__main__":
    main()
