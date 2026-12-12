"""Escalate the residue-period search with Lean-checked stride counterexamples."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from discovery import parity_switch as parity
from discovery import recursive as core
from discovery import residue_period as res
from discovery import revise, run

TASKS=("plainCharge","thirdFee","fifthMeter","braidedMeter","seventhFee","eighthMeter",
       "cubicMeter","lateMeter")
WINDOW=range(32)
PERIODS=range(1,9)
FIXTURE=Path(__file__).with_name("ExpandFixtures.lean").read_text()
SUPPORT="""
def observeQuadratic (a b c k : Nat) : Nat := a + b * k + c * costPairs k

theorem quadratic_stride_anchors (a b c : Nat) :
    observeQuadratic a b c 3 + 3 * observeQuadratic a b c 1 =
    3 * observeQuadratic a b c 2 + observeQuadratic a b c 0 := by
  simp only [observeQuadratic, costPairs, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero]
  omega
"""


def render(body):
    return res.render(FIXTURE+"\n"+SUPPORT+"\n"+body)


def oracle(lean,_tasks,_inputs):
    layout=[(name,n) for name in _tasks for n in _inputs]
    with tempfile.TemporaryDirectory(prefix="zeta-escalate-") as t:
        path=Path(t)/"Observe.lean"
        path.write_text(render("".join(f"#eval {name} {n}\n" for name,n in layout)))
        p=subprocess.run([lean,str(path)],cwd=t,text=True,capture_output=True,timeout=30)
    raw=p.stdout.strip().splitlines()
    if p.returncode or p.stderr.strip() or len(raw)!=len(layout) or any(
        not re.fullmatch("[0-9]+",v) for v in raw
    ):
        raise RuntimeError(p.stdout+p.stderr)
    return {name:{n:int(y) for (f,n),y in zip(layout,raw,strict=True) if f==name}
            for name in _tasks}


def stride_witness(observe,m):
    for residue in range(m):
        nt=tuple(residue+m*i for i in range(4))
        x,y,z,w=map(observe,nt)
        if w+3*y!=3*z+x:
            return {"indices":nt,"values":(x,y,z,w),"lhs":w+3*y,"rhs":3*z+x}
    return None


def certify_refutation(lean,statement,key,certs):
    code=f"theorem {key} : ¬ ({statement}) := by decide\n"
    if not run.check(lean,"",code,[key],render=render):
        raise RuntimeError(f"refutation failed: {key}")
    certs[key]=code


def evaluate(lean,name,bank,policy,certs):
    observe=parity.Reads(bank)
    trace,expansion=[],None
    for m in PERIODS:
        if m==5:
            if [t["period"] for t in trace]!=[1,2,3,4] or any(
                t["status"] not in {"checked_stride_exclusion","checked_sentinel_exclusion",
                                    "not_in_natural_grammar"} for t in trace
            ):
                raise RuntimeError("not enough evidence to expand")
            expansion={"after_rejecting":[1,2,3,4],"next_range":[5,6,7,8]}
        if policy=="prefetch_first":
            for n in range(3*m):
                observe(n)
        witness=stride_witness(observe,m)
        key=f"{policy}_{name}_m{m}"
        if witness:
            i,j,k,l=witness["indices"]
            certify_refutation(lean,f"{name} {l} + 3 * {name} {j} = 3 * {name} {k} + {name} {i}",
                               key+"_stride",certs)
            trace.append({"period":m,"status":"checked_stride_exclusion",**witness})
            continue
        rows=tuple(revise.differences([observe(i+m*j) for j in range(3)]) for i in range(m))
        if any(v<0 for col in rows for v in col):
            trace.append({"period":m,"status":"not_in_natural_grammar","coefficients":rows})
            continue
        target=observe(31)
        guess=res.predictions(rows,31)
        if target!=guess:
            certify_refutation(lean,f"{name} 31 = ({res.source_expr(rows,'31')})",
                               key+"_sentinel",certs)
            trace.append({"period":m,"status":"checked_sentinel_exclusion","n":31,
                          "actual":target,"predicted":guess})
            continue
        body=res.proof(name,rows,key,cover_divisors=True)
        ok=run.check(lean,"",body,[key],render=render)
        if ok:
            certs[key]=body
        trace.append({"period":m,"status":"proved" if ok else "unproved","coefficients":rows})
        return {"result":"proved" if ok else "unproved","period":m,"observations":observe.used,
                "trace":trace,"expansion":expansion,"coefficients":rows,
                "law":f"{name} n = {res.source_expr(rows)}"}
    return {"result":"no_supported_period","period":None,"observations":observe.used,
            "trace":trace,"expansion":expansion}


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
    bank=oracle(lean,TASKS,WINDOW)
    certs,report={},{}
    for policy in ("stride_first","prefetch_first"):
        cases={name:evaluate(lean,name,bank[name],policy,certs) for name in TASKS}
        if any(len(v["observations"])>32 or len(v["trace"])>8 for v in cases.values()):
            raise RuntimeError("period search exceeded budget")
        report[policy]={"cases":cases,"proved":sum(v["result"]=="proved" for v in cases.values()),
                        "observations":sum(len(v["observations"]) for v in cases.values()),
                        "adjudications":sum(t["status"]!="not_in_natural_grammar"
                                            for v in cases.values() for t in v["trace"])}
        print(policy, report[policy]["proved"],report[policy]["observations"],
              {k:(v["period"],v["result"]) for k,v in cases.items()},flush=True)
    x=report["stride_first"]["cases"]["lateMeter"]
    if x["result"]!="unproved":
        raise RuntimeError("late control did not exercise proof-limited abstention")
    late=oracle(lean,("lateMeter",),(40,))["lateMeter"][40]
    guess=res.predictions(x["coefficients"],40)
    certify_refutation(lean,f"lateMeter 40 = ({res.source_expr(x['coefficients'],'40')})",
                       "late_meter_reserved_refutation",certs)
    observed="".join(f"theorem seen_{name}_{n} : {name} {n} = {y} := by decide\n"
                      for name,rows in bank.items() for n,y in rows.items())
    names=["quadratic_stride_anchors",*certs]+[f"seen_{name}_{n}" for name in TASKS for n in WINDOW]
    body="\n".join(certs.values())+"\n"+observed
    if not run.check(lean,"",body,names,render=render):
        raise RuntimeError("combined certificate failed")
    a.out.mkdir(parents=True,exist_ok=False)
    ref=core.write(a.out,"Certificates.lean",render(body+"".join(
        f"#print axioms {name}\n" for name in names)).encode())
    core.write(a.out,"run.json",core.canonical({
        "lean":version,"arms":report,"reserved_diagnostic":{"n":40,"predicted":guess,"actual":late},
        "fixture_sha256":core.digest(FIXTURE.encode()),"certificate":ref,"trained":False,
    }))


if __name__=="__main__":
    main()
