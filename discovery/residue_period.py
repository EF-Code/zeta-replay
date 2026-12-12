"""Select a bounded residue period before a universal Lean proof attempt."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from discovery import parity_switch as parity
from discovery import program_cost as arith
from discovery import recursive as core
from discovery import revise, run

PERIODS=(1,2,3,4)
WINDOW=range(18)
TASKS=("plainCharge","oddCount","thirdFee","tripleScan","quarterFee","seventhFee")
FIXTURE=Path(__file__).with_name("ResidueFixtures.lean").read_text()


SUPPORT="""
theorem residue_square_in_newton_basis (k : Nat) : k * k = k + 2 * costPairs k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [costPairs, Nat.succ_mul, Nat.mul_succ, Nat.mul_add, Nat.add_mul] at ih ⊢ <;> omega

theorem residue_scaled_square (m k : Nat) :
    (m * k) * (m * k) = m * m * (k + 2 * costPairs k) := by
  calc
    _ = m * m * (k * k) := by ac_rfl
    _ = _ := by rw [residue_square_in_newton_basis k]
"""


def render(body):
    return parity.CONTEXT+"\n"+FIXTURE+"\n"+SUPPORT+"\n"+body


def oracle(lean):
    with tempfile.TemporaryDirectory(prefix="zeta-residue-") as t:
        path=Path(t)/"Observations.lean"
        path.write_text(render("".join(f"#eval {name} {n}\n" for name in TASKS for n in WINDOW)))
        p=subprocess.run([lean,str(path)],cwd=t,text=True,capture_output=True,timeout=30)
    raw=p.stdout.strip().splitlines()
    k=len(WINDOW)
    if p.returncode or p.stderr.strip() or len(raw)!=k*len(TASKS) or any(
        not re.fullmatch("[0-9]+",x) for x in raw
    ):
        raise RuntimeError(p.stdout+p.stderr)
    return {name:tuple(map(int,raw[i*k:i*k+k])) for i,name in enumerate(TASKS)}


def fit(observe,period):
    return tuple(revise.differences([observe(r+period*k) for k in range(3)]) for r in range(period))


def predictions(rows,n):
    m=len(rows)
    return arith.predictions(rows[n%m],n//m)


def source_expr(rows,arg="n"):
    m=len(rows)
    if m==1:
        return arith.expr(rows[0],arg)
    outputs=[arith.expr(poly,f"({arg} / {m})") for poly in rows]
    if len(set(outputs))==1:
        return outputs[0]
    return "".join(f"if {arg} % {m} = {r} then {v} else "
                   for r,v in enumerate(outputs[:-1]))+outputs[-1]


def proof(name,rows,key,*,cover_divisors=False):
    m=len(rows)
    if m==1:
        return parity.plain_proof(name,rows[0],key)
    if m==2:
        return parity.parity_proof(name,rows,key)
    pair=key+"_residue"
    def arg(i):
        return f"{m} * k"+(f" + {i}" if i else "")
    conjs=" ∧ ".join(f"{name} ({arg(i)}) = {arith.expr(c,'k')}" for i,c in enumerate(rows))
    ims=[f"ih_{i}" for i in range(m)]
    facts=[f"    have square : ({m} * k) * ({m} * k) = "
           f"{m} * {m} * (k + 2 * costPairs k) := residue_scaled_square {m} k\n"]
    facts.extend(["    have ite_yes (u v : Nat) : (if True then u else v) = u := rfl\n",
                  "    have ite_no (u v : Nat) : (if False then u else v) = v := rfl\n"])
    seen=["square","ite_yes","ite_no"]
    def just_k():
        return "clear "+ " ".join([*ims,*seen])+"; " if cover_divisors else ""
    for j in range(2*m):
        facts.append(f"    have mod_{j} : ({arg(j)}) % {m} = {j%m} := by {just_k()}omega\n")
        seen.append(f"mod_{j}")
        denominators = [d for d in range(2,m+1) if m%d==0] if cover_divisors else [m]
        for d in denominators:
            tag=f"div_{j}_{d}"
            factor="k" if m==d else f"{m//d} * k"
            facts.append(f"    have {tag} : ({arg(j)}) / {d} = {factor} + {j//d} := by {just_k()}omega\n")
            seen.append(tag)
    for x in range(m):
        for y in range(m):
            truth = x==y
            which = "left" if truth else "right"
            val = "u" if truth else "v"
            tag=f"ite_{x}_{y}"
            facts.append(f"    have {tag} (u v : Nat) : (if ({x} : Nat) = {y} then u else v) = {val} := ite_eq_{which} (by decide)\n")
            seen.append(tag)
    hints=", ".join([name,*ims,*seen,parity.REDUCTIONS,
                    "Nat.add_assoc","Nat.mul_add","Nat.add_mul"])
    body=(f"theorem {pair} (k : Nat) : {conjs} := by\n"
          "  induction k with\n  | zero => decide\n  | succ k ih =>\n"
          f"    rcases ih with ⟨{', '.join(ims)}⟩\n"+"".join(facts)+
          f"    rw [show {m} * (k + 1) = {m} * k + {m} by {just_k()}omega]\n"
          f"    simp only [{hints}] <;> "
          + (f"(clear {' '.join(seen)}; omega)" if cover_divisors else "omega") + "\n\n")
    body+=f"theorem {key} (n : Nat) : {name} n = {source_expr(rows)} := by\n"
    body+=f"  have hm : n % {m} < {m} := Nat.mod_lt n (by decide)\n"
    body+=f"  have hr : {' ∨ '.join(f'n % {m} = {j}' for j in range(m))} := by omega\n"
    body+="  rcases hr with "+" | ".join("h" for _ in rows)+"\n"
    for j in range(m):
        proj=".2"*j+(".1" if j<m-1 else "")
        body+=(f"  · have hn : n = {m} * (n / {m}) + {j} := by omega\n"
               f"    simpa [h] using (congrArg {name} hn).trans ({pair} (n / {m})){proj}\n")
    return body


def evaluate(lean,name,bank,arm,certs):
    observe=parity.Reads(bank)
    if arm=="wide":
        for n in WINDOW:
            observe(n)
    trace=[]
    for m in PERIODS:
        rows=fit(observe,m)
        if any(c<0 for row in rows for c in row):
            trace.append({"period":m,"status":"not_in_natural_grammar","coefficients":rows})
            continue
        audit=(list(range(3*m,4*m+2))+[11]) if arm=="incremental" else list(WINDOW)
        mismatch=None
        for n in dict.fromkeys(audit):
            y,z=observe(n),predictions(rows,n)
            if y!=z:
                mismatch=(n,y,z)
                break
        if mismatch is not None:
            n,actual,pred=mismatch
            key=f"{arm}_{name}_period_{m}_refuted"
            code=f"theorem {key} : ¬ ({name} {n} = ({source_expr(rows,str(n))})) := by decide\n"
            if not run.check(lean,"",code,[key],render=render):
                raise RuntimeError(f"counterexample did not verify: {key}")
            certs[key]=code
            trace.append({"period":m,"status":"lean_refuted","n":n,"actual":actual,"predicted":pred})
            continue
        key=f"{arm}_{name}_law"
        body=proof(name,rows,key)
        ok=run.check(lean,"",body,[key],render=render)
        if ok:
            certs[key]=body
        trace.append({"period":m,"status":"proved" if ok else "unproved","coefficients":rows})
        return {"proof":ok,"result":"proved" if ok else "unproved","period":m,
                "law":f"{name} n = {source_expr(rows)}",
                "observations":observe.used,"trace":trace}
    return {"proof":False,"result":"no_supported_period","period":None,
            "observations":observe.used,"trace":trace}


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
    bank=oracle(lean)
    certs,report={},{}
    for arm in ("incremental","wide"):
        rows={n:evaluate(lean,n,bank[n],arm,certs) for n in TASKS}
        def check_count(row):
            return sum(t["status"]!="not_in_natural_grammar" for t in row["trace"])
        if any(check_count(v)>4 or len(v["observations"])>18 for v in rows.values()):
            raise RuntimeError("policy budget exceeded")
        report[arm]={"proved":sum(v["proof"] for v in rows.values()),"tasks":rows,
                     "observations":sum(len(v["observations"]) for v in rows.values()),
                     "adjudications":sum(check_count(v) for v in rows.values())}
        print(arm,report[arm]["proved"],report[arm]["observations"],
              {k:(v["period"],v["result"]) for k,v in rows.items()},flush=True)
    obs="".join(f"theorem observed_{name}_{n} : {name} {n} = {v} := by decide\n"
                for name,values in bank.items() for n,v in enumerate(values))
    names=list(certs)+[f"observed_{name}_{n}" for name in TASKS for n in WINDOW]
    body="\n".join(certs.values())+"\n"+obs
    if not run.check(lean,"",body,names,render=render):
        raise RuntimeError("combined certificate failed")
    a.out.mkdir(parents=True,exist_ok=False)
    ref=core.write(a.out,"Certificates.lean",render(body+"".join(
        f"#print axioms {name}\n" for name in names)).encode())
    core.write(a.out,"run.json",core.canonical({
        "lean":version,"arms":report,"supported_periods":PERIODS,
        "budget":{"per_case_observations":18,"per_case_adjudications":4},
        "fixture_sha256":core.digest(FIXTURE.encode()),"certificate":ref,"trained":False,
    }))


if __name__=="__main__":
    main()
