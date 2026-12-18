"""Post-hoc modular sensitivity analysis on mixed-quadratic residuals."""
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import argparse
from itertools import product
import json
from pathlib import Path
import shutil
import subprocess

from discovery import conjecture_triage as triage, contest_gate, contest_modular as cm


def find(row):
    names,left,right = cm.parse(row["statement"])
    for m in range(32,257):
        if not any(cm.value(left,env,m) == cm.value(right,env,m)
                   for values in product(range(m), repeat=len(names))
                   for env in (dict(zip(names,values)),)):
            return row["id"],m
    return row["id"],None


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    p.add_argument("--out",required=True,type=Path)
    args = p.parse_args()
    lean = shutil.which(args.lean)
    lean = str(Path(lean).resolve()) if lean else None
    if not lean or "version 4.36.0," not in subprocess.check_output([lean,"--version"],text=True):
        p.error("expected Lean 4.36.0")
    library = cm.LIB.read_text()
    results = args.out/"results.json"
    residuals = [r for r in json.loads(results.read_text())["rows"] if r["baseline"]=="unresolved"]
    def certify(pair):
        row, (id_, m) = pair
        if row["id"] != id_:
            raise AssertionError(id_)
        entry = dict(id=id_,modulus=m)
        if m is None:
            return entry, None
        verdict, source = triage.certificate(
            lean,row,"wide",cm.prove(cm.parse(row["statement"]),m),library)
        entry["check"] = verdict
        return entry, source[source.index("\ntheorem case_"):] if verdict["accepted"] else None

    with ProcessPoolExecutor(4) as pool:
        moduli = list(pool.map(find,residuals))
    with ThreadPoolExecutor(4) as pool:
        checked = list(pool.map(certify,zip(residuals,moduli,strict=True)))
    validated = [r for r,_ in checked]
    code = [proof for _,proof in checked if proof is not None]
    summary = dict(results_sha256=triage.digest(results.read_bytes()),moduli=[32,256],exploratory=True,
                   certified=len(code),residuals=len(residuals),rows=validated)
    (args.out/"wide-moduli.json").write_text(triage.encode(summary))
    (args.out/"WideModuli.lean").write_text(contest_gate.HEADER+library+"\n".join(code))
    print(len(code),"/",len(residuals))


if __name__ == "__main__":
    main()
