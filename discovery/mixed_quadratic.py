"""Evaluate a finite-box certificate on non-diagonal positive quadratic forms."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
from math import isqrt
from pathlib import Path
import shutil
import subprocess

from discovery import conjecture_triage as triage, contest_gate, contest_modular
from discovery.quadratic_box import BOUND

# Determinants differ even after a unimodular integer change of basis from
# all four diagonal quadratic families in the original pilot.
FORMS = ((2, 1, 3), (2, -3, 5), (3, 4, 5), (3, -5, 7))
PER_FORM = 12
VERSION = "mixed-quadratic-v1"
RADIUS = 20


def candidates():
    for a, b, c in FORMS:
        constants = sorted(range(301, 501), key=lambda n:
                           triage.digest(f"{VERSION}:{a}:{b}:{c}:{n}".encode()))
        for n in constants[:PER_FORM]:
            yield dict(id=f"case_mixed_{a}_{'m' if b < 0 else 'p'}{abs(b)}_{c}_{n}",
                       a=a,b=b,c=c,n=n)


def form(a, b, c, x, y):
    op = "+" if b >= 0 else "-"
    return f"{a} * {x} ^ 2 {op} {abs(b)} * {x} * {y} + {c} * {y} ^ 2"


def statement(a, b, c, n):
    return f"(x y : ℤ) : {form(a, b, c, 'x', 'y')} ≠ {n}"


def bounds(a, b, c, n):
    d = 4*a*c - b*b
    if not (1 <= a <= 7 and 1 <= c <= 7 and 1 <= abs(b) <= 7 and
            1 <= n <= 500 and d > 0):
        raise ValueError("outside the supported mixed positive definite grammar")
    return isqrt((4*c*n)//d) + 1, isqrt((4*a*n)//d) + 1


def box_proof(a, b, c, n):
    d = 4*a*c - b*b
    k, l = bounds(a, b, c, n)
    q = form(a, b, c, "x", "y")
    return f"""intro h
have hxid : {d} * x^2 + (2*{c}*y+({b})*x)^2 = 4*{c} * ({q}) := by grind
have hyid : {d} * y^2 + (2*{a}*x+({b})*y)^2 = 4*{a} * ({q}) := by grind
have hnx := Int.sq_nonneg (2*{c}*y+({b})*x)
have hny := Int.sq_nonneg (2*{a}*x+({b})*y)
rw [h] at hxid hyid
have hx := zr_box_bound x {k} (by decide) (by omega)
have hy := zr_box_bound y {l} (by decide) (by omega)
let i : Fin {2*k+1} := ⟨(x+{k}).toNat, by omega⟩
let j : Fin {2*l+1} := ⟨(y+{l}).toNat, by omega⟩
have hi : (i.val : Int) - {k} = x := by dsimp [i]; omega
have hj : (j.val : Int) - {l} = y := by dsimp [j]; omega
have ht : ∀ (i : Fin {2*k+1}) (j : Fin {2*l+1}), {form(a,b,c,f'((i.val : Int)-{k})',f'((j.val : Int)-{l})')} ≠ {n} := by decide +kernel
exact ht i j (by rw [hi,hj]; exact h)"""


def witness(a,b,c,n,k,l):
    return next(((x,y) for x,y in product(range(-k,k+1),range(-l,l+1))
                 if a*x*x+b*x*y+c*y*y == n), None)


def score(lean, case, library):
    a,b,c,n = (case[k] for k in ("a","b","c","n"))
    goal = dict(id=case["id"], statement=statement(a,b,c,n))
    match = contest_modular.parse(goal["statement"])
    if match is None:
        raise AssertionError("mixed form did not parse")
    k,l = bounds(a,b,c,n)
    counterexample = witness(a,b,c,n,RADIUS,RADIUS)
    modulus,_ = contest_modular.find(match)
    row = dict(**case, statement=goal["statement"], modulus=modulus, bounds=[k,l])
    proofs = []
    for name, proof, prelude in (
        ("grind","grind",""),
        *((("modular",contest_modular.prove(match,modulus),library),) if modulus else ()),
    ):
        row[name], code = triage.certificate(lean,goal,name,proof,prelude)
        if row[name]["accepted"]:
            proofs.append(code)
    baseline_proof = bool(proofs)
    if counterexample and baseline_proof:
        raise AssertionError("contradictory baseline verdict")
    row["baseline"] = "proved" if baseline_proof else "unresolved"
    if counterexample is None and not baseline_proof:
        counterexample = witness(a,b,c,n,k,l)
        if counterexample is None:
            row["box"], code = triage.certificate(lean,goal,"box",box_proof(a,b,c,n),BOUND)
            if row["box"]["accepted"]:
                proofs.append(code)
    row["verdict"] = "proved" if proofs else "unresolved"
    if counterexample is not None:
        x,y = counterexample
        neg = dict(goal, statement=f": ¬ (∀ x y : ℤ, {form(a,b,c,'x','y')} ≠ {n})")
        row["witness"] = counterexample
        row["refutation"], code = triage.certificate(
            lean,neg,"refutation",f"intro h\nexact h ({x}) ({y}) (by decide)")
        if not row["refutation"]["accepted"]:
            raise AssertionError(row)
        proofs.append(code)
        row["verdict"] = "refuted"
        if abs(x) <= RADIUS and abs(y) <= RADIUS:
            row["baseline"] = "refuted"
    return row, proofs


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    p.add_argument("--out",required=True,type=Path)
    p.add_argument("--freeze",action="store_true")
    p.add_argument("--workers",default=4,type=int)
    args = p.parse_args()
    manifest = args.out/"candidates.json"
    raw = triage.encode(list(candidates()))
    if args.freeze:
        with manifest.open("x",encoding="utf8") as f:
            f.write(raw)
        print(triage.digest(raw.encode()))
        return
    if manifest.read_bytes() != raw.encode():
        p.error("manifest differs from the frozen rule")
    lean = shutil.which(args.lean)
    lean = str(Path(lean).resolve()) if lean else None
    version = subprocess.check_output([lean,"--version"],text=True).strip() if lean else ""
    if "version 4.36.0," not in version:
        p.error("expected Lean 4.36.0")
    library = contest_modular.LIB.read_text()
    with ThreadPoolExecutor(args.workers) as pool:
        scored = list(pool.map(lambda case: score(lean,case,library),json.loads(raw)))
    # A known equality: 2*2² + 2*1 + 3*1² = 13.
    neg, _ = triage.certificate(lean,dict(id="mixed_false_control",
        statement=statement(2,1,3,13)),"box",box_proof(2,1,3,13),BOUND)
    if neg["accepted"]:
        raise AssertionError("certified a false claim")
    rows = [r for r, _ in scored]
    summary = dict(lean=version,candidate_sha256=triage.digest(raw.encode()),
                   baseline=dict(Counter(r["baseline"] for r in rows)),
                   verdicts=dict(Counter(r["verdict"] for r in rows)),
                   box_attempts=sum("box" in r for r in rows),
                   false_control=neg,trained=False)
    proofs = [p[p.index("\ntheorem case_"):] for _, ps in scored for p in ps]
    (args.out/"Certificates.lean").write_text(contest_gate.HEADER+library+"\n"+BOUND+
                                              "\n".join(proofs))
    (args.out/"results.json").write_text(triage.encode(dict(summary=summary, rows=rows)))
    print(triage.encode(summary))


if __name__ == "__main__":
    main()
