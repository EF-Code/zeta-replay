"""Frozen small pilot separating conjecture, refutation, proof and novelty."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
from itertools import product
import json
from pathlib import Path
import re
import shutil
import subprocess

from discovery import contest_gate, contest_modular, staged_gate

FAMILIES = ((1, 1, 2), (1, 2, 2), (1, 3, 2), (2, 3, 2), (1, 2, 3), (2, 5, 3))
SMALL, LARGE, PER_FAMILY = 2, 20, 12
VERSION = "triage-2026-12-18-v1"


def check_box(a, b, degree, n, radius):
    """Try an exact integer counterexample, checking a symmetric box."""
    return next(((x, y) for x, y in product(range(-radius, radius + 1), repeat=2)
                 if a * x**degree + b * y**degree == n), None)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, indent=2) + "\n"


def candidates():
    for a, b, d in FAMILIES:
        entries = [n for n in range(12, 151) if check_box(a, b, d, n, SMALL) is None]
        key = lambda n: digest(f"{VERSION}:{a}:{b}:{d}:{n}".encode())
        for n in sorted(entries, key=key)[:PER_FAMILY]:
            yield {"id": f"case_{a}_{b}_{d}_{n}", "a": a, "b": b, "degree": d, "n": n}


def body(row, proof, name, prelude=""):
    return contest_gate.render(row, name, proof, prelude) + f"\n#print axioms {name}\n"


def certificate(lean, row, suffix, proof, prelude=""):
    name = row["id"] + "_" + suffix
    source = body(row, proof, name, prelude)
    ok, output = staged_gate.check(lean, source, name)
    return {"accepted": ok, "receipt": output if ok else output.splitlines()[0]}, source


def score(lean, case, modular_library):
    a, b, d, n = (case[k] for k in ("a", "b", "degree", "n"))
    statement = f"(x y : ℤ) : {a} * x ^ {d} + {b} * y ^ {d} ≠ {n}"
    row = {"statement": statement, "id": case["id"]}
    answer = {**case, "statement": statement, "novelty": "not_assessed"}
    proofs = {}
    answer["grind"], code = certificate(lean, row, "grind", "grind")
    if answer["grind"]["accepted"]:
        proofs["grind"] = code
    witness = check_box(a, b, d, n, LARGE)
    match = contest_modular.parse(statement)
    if match is None:
        raise AssertionError("in-scope generated claim failed to parse")
    modulus, _ = contest_modular.find(match)
    answer["modulus"] = modulus
    if modulus is not None:
        if witness is not None:
            raise AssertionError("arithmetical checks gave inconsistent results")
        answer["modular"], code = certificate(lean, row, "modular",
                                               contest_modular.prove(match, modulus),
                                               modular_library)
        if answer["modular"]["accepted"]:
            proofs["modular"] = code
    if witness is not None:
        x, y = witness
        ne = statement.split(") : ", 1)[1]
        refute = {**row, "statement": f": ¬ (∀ x y : ℤ, {ne})"}
        answer["witness"] = witness
        answer["refutation"], code = certificate(
            lean, refute, "refutation", f"intro h\nexact h ({x}) ({y}) (by decide)")
        if not answer["refutation"]["accepted"] or answer["grind"]["accepted"]:
            raise AssertionError(f"bad witness classification: {answer}")
        proofs["refutation"] = code
    if "refutation" in proofs:
        answer["verdict"] = "refuted"
    elif any(p in proofs for p in ("grind", "modular")):
        answer["verdict"] = "proved"
    else:
        answer["verdict"] = "unresolved"
    return answer, proofs


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--freeze", action="store_true")
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    raw = encode(list(candidates()))
    manifest = args.out / "candidates.json"
    if args.freeze:
        with manifest.open("x", encoding="utf8") as f:
            f.write(raw)
        print(digest(raw.encode()))
        return
    if manifest.read_bytes() != raw.encode():
        p.error("candidate manifest did not match the frozen generation rule")
    lean = shutil.which(args.lean)
    if lean is None:
        p.error("Lean not found")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(r"version 4\.36\.0,", version):
        p.error("expected Lean 4.36.0")
    canary, _ = certificate(lean, {"id": "triage", "statement": ": False"}, "admission", "sorry")
    if canary["accepted"]:
        raise AssertionError("admission canary passed")
    library = contest_modular.LIB.read_text()
    with ThreadPoolExecutor(args.workers) as pool:
        result = list(pool.map(lambda c: score(lean, c, library), json.loads(raw)))
    rows = [r for r, _ in result]
    summary = {"lean": version, "candidate_sha256": digest(raw.encode()), "trained": False,
               "n": len(rows), "verdicts": dict(Counter(r["verdict"] for r in rows)),
               "grind_proved": sum(r["grind"]["accepted"] for r in rows),
               "modular_proved": sum(r.get("modular", {}).get("accepted", False) for r in rows),
               "admission_rejected": True, "novelty_claims": 0}
    (args.out / "results.json").write_text(encode({"summary": summary, "rows": rows}))
    # One independently replayable file; include core and modular prelude once.
    proofs = [re.search(r"(?ms)^theorem case_.*", text).group(0)
              for _, ps in result for text in ps.values()]
    (args.out / "Certificates.lean").write_text(contest_gate.HEADER + library + "\n" + "\n".join(proofs))
    print(encode(summary))


if __name__ == "__main__":
    main()
