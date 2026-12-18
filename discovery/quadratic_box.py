"""Certify bounded exhaustive search for positive diagonal quadratic forms."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from math import isqrt
from pathlib import Path
import shutil
import subprocess

from discovery import conjecture_triage as triage, contest_gate, contest_modular

BOUND = """theorem zr_box_bound (z k : Int) (hk : 0 ≤ k) (h : z^2 < k^2) : -k ≤ z ∧ z ≤ k := by
  constructor
  · apply Classical.byContradiction
    intro hn
    have hp : 0 ≤ (z+k)*(z-k) := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hid : z^2 = (z+k)*(z-k)+k^2 := by grind
    omega
  · apply Classical.byContradiction
    intro hn
    have hp : 0 ≤ (z+k)*(z-k) := Int.mul_nonneg (by omega) (by omega)
    have hid : z^2 = (z+k)*(z-k)+k^2 := by grind
    omega
"""


def quadratic_proof(a, b, n):
    if not (1 <= a <= 5 and 1 <= b <= 5 and 1 <= n <= 300):
        raise ValueError("outside the bounded positive quadratic grammar")
    k = isqrt(n) + 1
    span = 2*k+1
    return f"""intro h
have hx0 : 0 ≤ x^2 := Int.sq_nonneg x
have hy0 : 0 ≤ y^2 := Int.sq_nonneg y
have hx := zr_box_bound x {k} (by decide) (by omega)
have hy := zr_box_bound y {k} (by decide) (by omega)
let i : Fin {span} := ⟨(x+{k}).toNat, by omega⟩
let j : Fin {span} := ⟨(y+{k}).toNat, by omega⟩
have hi : (i.val : Int) - {k} = x := by dsimp [i]; omega
have hj : (j.val : Int) - {k} = y := by dsimp [j]; omega
have ht : ∀ i j : Fin {span}, {a} * ((i.val : Int)-{k})^2 + {b} * ((j.val : Int)-{k})^2 ≠ {n} := by decide +kernel
exact ht i j (by rw [hi,hj]; exact h)"""


def future_cases():
    for a, b, d in triage.FAMILIES:
        if d != 2:
            continue
        ns = sorted(range(151, 301),key=lambda n: triage.digest(f"quadratic-holdout-1:{a}:{b}:{n}".encode()))
        for n in ns[:12]:
            yield dict(id=f"case_holdout_{a}_{b}_{n}",a=a,b=b,degree=d,n=n)


def score(lean, r):
    if r["degree"] != 2 or r["verdict"] != "unresolved":
        return r, None
    row = dict(statement=r["statement"], id=r["id"])
    check, proof = triage.certificate(
        lean, row, "box", quadratic_proof(r["a"],r["b"],r["n"]), BOUND)
    return {**r, "box": check, "verdict": "proved" if check["accepted"] else "unresolved"}, proof if check["accepted"] else None


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--freeze",action="store_true")
    a=p.parse_args()
    manifest=a.out/"quadratic-holdout.json"
    raw=triage.encode(list(future_cases()))
    if a.freeze:
        with manifest.open("x",encoding="utf8") as f:f.write(raw)
        return
    if manifest.read_bytes()!=raw.encode():
        p.error("holdout manifest mismatch")
    lean=shutil.which(a.lean)
    if not lean or "version 4.36.0," not in subprocess.check_output([lean,"--version"],text=True):
        p.error("expected Lean 4.36.0")
    old=json.loads((a.out/"results.json").read_text())
    initial=old["rows"]
    library=contest_modular.LIB.read_text()
    with ThreadPoolExecutor(4) as pool:
        hold=list(pool.map(lambda r: triage.score(lean,r,library),json.loads(raw)))
        old_res=list(pool.map(lambda r: score(lean,r),initial))
        new_res=list(pool.map(lambda r: score(lean,r),[r for r,_ in hold]))
    control=dict(id="case_false_control",statement="(x y : ℤ) : 1 * x ^ 2 + 1 * y ^ 2 ≠ 25")
    negative,_=triage.certificate(lean,control,"box",quadratic_proof(1,1,25),BOUND)
    if negative["accepted"]:
        raise AssertionError("false claim certified by box")
    def counts(rows):
        return dict(Counter(x["verdict"] for x in rows))
    summary={"old_before":counts(initial),"old_after":counts([r for r,_ in old_res]),
             "holdout_before":counts([r for r,_ in hold]),"holdout_after":counts([r for r,_ in new_res]),
             "holdout_sha256":triage.digest(raw.encode()),"negative_control":negative}
    (a.out/"quadratic-results.json").write_text(triage.encode({"summary":summary,
        "holdout":[r for r,_ in new_res],"additions":[r for r,p in old_res if p]}))
    marker="theorem case_"
    proof_list=[p[p.rindex(marker):] for _,p in old_res+new_res if p]
    for _,ps in hold:
        proof_list.extend(p[p.rindex(marker):] for p in ps.values())
    (a.out/"QuadraticCertificates.lean").write_text(contest_gate.HEADER+library+"\n"+BOUND+"\n"+"\n".join(proof_list))
    print(triage.encode(summary))


if __name__=="__main__":
    main()
