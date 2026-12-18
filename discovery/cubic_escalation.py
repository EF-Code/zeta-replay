"""Exploratory wider residue search on the original unresolved cubic cases."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess

from discovery import conjecture_triage as triage, contest_gate, contest_modular

CAP, BOX = 256, 1000


def witness(a, b, n):
    powers = {a*x**3:x for x in range(-BOX,BOX+1)}
    return next(((powers[n-b*y**3],y) for y in range(-BOX,BOX+1)
                 if n-b*y**3 in powers), None)


def obstruction(a, b, n):
    for m in range(max(contest_modular.MODULI)+1,CAP+1):
        left = {a*pow(x,3,m)%m for x in range(m)}
        right = {(n-b*pow(y,3,m))%m for y in range(m)}
        if left.isdisjoint(right):
            return m
    return None


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    p.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    lean=shutil.which(args.lean)
    if not lean or "version 4.36.0," not in subprocess.check_output([lean,"--version"],text=True):
        p.error("expected Lean 4.36.0")
    source=(args.out/"results.json").read_bytes()
    records=[]; proofs=[]
    library=contest_modular.LIB.read_text()
    for r in json.loads(source)["rows"]:
        if (r["degree"], r["verdict"])!=(3,"unresolved"):
            continue
        a,b,n=(r[k] for k in ("a","b","n"))
        w=witness(a,b,n); m=obstruction(a,b,n)
        outcome=dict(id=r["id"],witness=w,modulus=m,verdict="unresolved")
        if w is not None:
            if m is not None:
                raise AssertionError("contradictory arithmetic tests")
            x,y=w
            ne=r["statement"].split(") : ",1)[1]
            refutation={**r,"statement":f": ¬ (∀ x y : ℤ, {ne})"}
            receipt, src=triage.certificate(lean,refutation,"wide_refutation",
                                               f"intro h\nexact h ({x}) ({y}) (by decide)")
            outcome.update(receipt=receipt,verdict="refuted" if receipt["accepted"] else "unresolved")
            if receipt["accepted"]:
                proofs.append(src[src.rindex("theorem case_"):])
        if m is not None:
            parsed=contest_modular.parse(r["statement"])
            receipt,src=triage.certificate(lean,r,"wide_modulus",contest_modular.prove(parsed,m),library)
            outcome.update(receipt=receipt,verdict="proved" if receipt["accepted"] else "unresolved")
            if receipt["accepted"]:
                proofs.append(src[src.rindex("theorem case_"):])
        records.append(outcome)
    (args.out/"CubicCertificates.lean").write_text(contest_gate.HEADER+library+"\n"+"\n".join(proofs))
    (args.out/"cubic-escalation.json").write_text(triage.encode(
        {"exploratory":True,"base_results_sha256":triage.digest(source),
         "max_modulus":CAP,"witness_radius":BOX,"cases":records}))


if __name__=="__main__":
    main()
