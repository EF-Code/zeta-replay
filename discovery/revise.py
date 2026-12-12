"""Compare fixed-scope repair with counterexample-guided parameterized revision."""
from __future__ import annotations

import argparse
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import re
import shutil
import subprocess

from discovery import quadratic as q
from discovery import recursive as core
from discovery import run

ROOT=Path(__file__).resolve().parents[1]
ARCHIVE=ROOT/"experiments/quadratic-probes/run.json"
ARCHIVE_SHA="a4dc68e3bde27ebd14a4557867c9bc789ef73148d6e68575dc6a862d12caa0e6"
PROBES=q.PANELS["order_aware_basis"]
FIXED=(3,4)
EXTRAPOLATE=(5,7,9,12)
CAPS=(4,1,6,1,2,2,2)
LEAN_SUPPORT="""
namespace ZetaDiscovery
open Step

def repeatWhole : Nat → List Step → List Step
  | 0, _ => []
  | n + 1, xs => repeatWhole n xs ++ xs

def copyPairs : Nat → Nat
  | 0 => 0
  | n + 1 => copyPairs n + n

theorem repeatRights (n : Nat) (xs : List Step) :
    rights (repeatWhole n xs) = n * rights xs := by
  induction n with
  | zero => simp [repeatWhole, rights]
  | succ n ih =>
    simp only [repeatWhole, qRightsAppend, ih, Nat.succ_mul]

end ZetaDiscovery
"""


def render(body):
    return q.render(LEAN_SUPPORT+"\n"+body)


def observed(n,word):
    return run.Stats.measure(word*n).area


def solve(rows, values):
    """Exact square linear solve; never round a non-integral coefficient."""
    if len(rows)!=len(values) or any(len(r)!=len(rows) for r in rows):
        raise ValueError("not a square observation system")
    a=[list(map(Fraction,(*row,v))) for row,v in zip(rows,values,strict=True)]
    for i in range(len(a)):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:
            raise ValueError("rank-deficient observations")
        a[i],a[j]=a[j],a[i]
        pivot=a[i][i]
        a[i]=[v/pivot for v in a[i]]
        for j in range(len(a)):
            if j!=i:
                coef=a[j][i]
                a[j]=[v-coef*w for v,w in zip(a[j],a[i],strict=True)]
    x=[row[-1] for row in a]
    if any(v.denominator!=1 or v<0 for v in x):
        raise ValueError("result does not fit the natural-coefficient grammar")
    return tuple(map(int,x))


def observe(n):
    vals=tuple(observed(n,w) for w in PROBES)
    coefficients=solve(list(map(q.coordinates,PROBES)),vals)
    return {"n":n,"words":PROBES,"observations":vals,"coefficients":coefficients}


def differences(samples):
    """Interpolate consecutive samples from zero in the Newton basis."""
    active=list(samples)
    head=[]
    while active:
        head.append(active[0])
        active=[b-a for a,b in itertools.pairwise(active)]
    return tuple(head)


def symbolic(samples):
    if [x["n"] for x in samples] != list(range(len(samples))):
        raise ValueError("need consecutive samples starting at zero")
    coeffs=tuple(differences(col) for col in zip(*(x["coefficients"] for x in samples),strict=True))
    if len(samples)>3 or any(x<0 for row in coeffs for x in row):
        raise ValueError("expression outside the degree-two natural grammar")
    return coeffs


def at(law,n):
    return q.Formula(tuple(sum(v*math.comb(n,i) for i,v in enumerate(row)) for row in law))


def lean_expr(law, arg="n"):
    factors=("1",arg,f"copyPairs {arg}")
    terms=[]
    for name,row in zip(q.TERMS,law,strict=True):
        inner=[]
        for i,k in enumerate(row):
            if k:
                if i==0:
                    inner.append(str(k))
                else:
                    inner.append(factors[i] if k==1 else f"{k} * {factors[i]}")
        if not inner:
            continue
        coeff=inner[0] if len(inner)==1 else "("+" + ".join(inner)+")"
        terms.append(coeff if name=="1" else name if coeff=="1" else f"({coeff}) * {name}")
    return " + ".join(terms) or "0"


def counterexample(law, counts):
    for n in counts:
        f=at(law,n)
        for w in run.words(0,3):
            y=observed(n,w)
            guess=f.on(q.coordinates(w))
            if y!=guess:
                return {"copies":n,"word":w,"observed":y,"predicted":guess}
    return None


def refute(name,n,word,f):
    steps=", ".join({"D":"down","R":"right"}[c] for c in word)
    statement=f"area (repeatWhole {n} xs) = {f.lean()}"
    proposition=re.sub(r"\bxs\b",f"([{steps}] : List Step)",statement)
    return f"theorem {name} : ¬ ({proposition}) := by decide\n",statement


def fixed(n,f):
    statement=f"area (repeatWhole {n} xs) = {f.lean()}"
    code=(f"theorem fixed_{n} (xs : List Step) : {statement} := by\n"
          "  simp only [repeatWhole, area, rights, qAreaAppend, qRightsAppend, "
          "Nat.zero_mul, Nat.zero_add, Nat.add_mul] <;> omega\n")
    return code,statement


def universal(law):
    statement=f"area (repeatWhole n xs) = {lean_expr(law)}"
    body=(f"theorem revised_all_counts (n : Nat) (xs : List Step) : {statement} := by\n"
          "  induction n with\n"
          "  | zero => simp [repeatWhole, area, copyPairs]\n"
          "  | succ n ih =>\n"
          "    simp only [repeatWhole, qAreaAppend, repeatRights, ih, copyPairs,\n"
          "               Nat.succ_mul, Nat.add_mul, Nat.mul_assoc] <;> omega\n")
    return body,statement


def attest(lean,code,name):
    if not run.check(lean,"",code,[name],render=render):
        raise RuntimeError(f"Lean did not verify {name}")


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
    old_raw=ARCHIVE.read_bytes()
    if core.digest(old_raw)!=ARCHIVE_SHA:
        raise ValueError("prior adaptive refutation does not match the frozen artifact")
    old=json.loads(old_raw)["exploratory_adaptive"]["qTriple"]
    w=old["witness"]
    old_formula=q.Formula(tuple(old["coefficients"]))
    if old["status"]!="refuted" or (observed(3,w["word"]),old_formula.on(q.coordinates(w["word"])))!=(w["lhs"],w["rhs"]):
        raise ValueError("archived counterexample did not reproduce")
    common,_=refute("prior_tripled_refutation",3,w["word"],old_formula)
    attest(lean,common,"prior_tripled_refutation")
    evidence={0:observe(0),1:observe(1)}
    first=symbolic(list(evidence.values()))
    witness=counterexample(first,(2,3))
    if witness is None:
        raise RuntimeError("no checked trigger for grammar revision")
    n=witness["copies"]
    rejected,old_statement=refute("linear_generalization_refuted",n,witness["word"],at(first,n))
    attest(lean,rejected,"linear_generalization_refuted")
    evidence[n]=observe(n)
    corrected=symbolic(list(evidence.values()))
    triple=observe(3)
    if at(corrected,3).coeffs!=tuple(triple["coefficients"]):
        raise RuntimeError("revision does not explain the original tripled path")
    prove,statement=universal(corrected)
    attest(lean,prove,"revised_all_counts")
    baseline=[]
    fixed_codes=[]
    for n in FIXED:
        result=triple if n==3 else observe(n)
        if any(v>cap for v,cap in zip(result["coefficients"],CAPS,strict=True)):
            raise RuntimeError("fixed-width repair is out of its declared grammar")
        f=q.Formula(tuple(result["coefficients"]))
        code,stmt=fixed(n,f)
        attest(lean,code,f"fixed_{n}")
        fixed_codes.append(code)
        baseline.append({"n":n,"statement":stmt,"observation":result})
    checks=[]
    for n in EXTRAPOLATE:
        expected=at(corrected,n)
        cases=list(run.words(0,4))
        if any(observed(n,w)!=expected.on(q.coordinates(w)) for w in cases):
            raise RuntimeError("separate numeric extrapolation disagreed")
        checks.append({"n":n,"small_paths":len(cases),"specialization":f"check_{n}",
                       "fixed_baseline_has_certificate":n in FIXED})
    extra="".join(
        f"theorem check_{n} (xs : List Step) : area (repeatWhole {n} xs) = "
        f"{lean_expr(corrected, str(n))} := "
        f"revised_all_counts {n} xs\n"
        for n in EXTRAPOLATE)
    body=common+rejected+prove+"".join(fixed_codes)+extra
    names=["ZetaDiscovery.repeatRights","prior_tripled_refutation","linear_generalization_refuted",
           "revised_all_counts",*(f"fixed_{n}" for n in FIXED),*(f"check_{n}" for n in EXTRAPOLATE)]
    if not run.check(lean,"",body,names,render=render):
        raise RuntimeError("combined Lean certificate failed")
    a.out.mkdir(parents=True,exist_ok=False)
    obj=core.write(a.out,"Certificates.lean",render(body+"".join(f"#print axioms {name}\n" for name in names)).encode())
    core.write(a.out,"run.json",core.canonical({
        "lean":version,"source_sha256":ARCHIVE_SHA,"archived_counterexample":w,
        "guidance":{"initial_samples":[0,1],"refuted_instance":old_statement,"counterexample":witness,
                    "samples":list(evidence.values()),"triple_check":triple,
                    "coefficient_sequence_newton_basis":corrected,
                    "universal_statement":statement,"adjudication_queries":2},
        "widened_fixed":{"caps":CAPS,"certificates":baseline,"adjudication_queries":2},
        "fresh_checks":checks,"certificate":obj,"trained":False,
    }))
    print(statement,flush=True)
    print("fixed scopes", FIXED,"specialized at",EXTRAPOLATE,"counterexample",witness,flush=True)


if __name__=="__main__":
    main()
