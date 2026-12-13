"""Compare authored digit-set proof composition against unassisted search."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess

from discovery import erdos_bench as bench, recursive as core, run

LIBRARY = bench.ROOT / "Composition.lean"
FIXTURE = bench.ROOT / "composition.json"
LEMMAS = ("zrPrefix", "zrTruncate", "zrPairTruncate")


def cutoff(base: int, value: int) -> int:
    if base < 2 or value < 0:
        raise ValueError("expected a base of at least 2 and a natural target")
    depth, power = 0, 1
    while power <= value:
        depth += 1
        power *= base
    return depth


def goal(b: int, c: int, z: int) -> str:
    return f"∀ (m n : Nat), {z} ∉ zrSums (zrDigits {b} m) (zrDigits {c} n)"


def reduced_proof(b: int, c: int, z: int, k: int, l: int) -> str:
    return f"""intro m n h
have hf : {z} ∉ zrSums (zrDigits {b} {k}) (zrDigits {c} {l}) := by decide
apply hf
exact zrPairTruncate (by decide) (by decide) (by decide) (by decide) h"""


def evaluate(lean):
    lib = LIBRARY.read_text()
    for canary, tactics, expected in (("True", "trivial", True), ("False", "sorry", False)):
        if bench.check(lean, bench.source(canary, tactics, "canary"), ["canary"])[0] != expected:
            raise RuntimeError("proof gate canary disagreed")
    if not bench.check(lean, lib, LEMMAS)[0]:
        raise RuntimeError("composition library did not verify")
    cases, proofs = [], {}
    for case in json.loads(FIXTURE.read_text()):
        b, c = case["bases"]
        z, cid = case["value"], case["id"]
        k, l = cutoff(b, z), cutoff(c, z)
        statement = goal(b, c, z)
        row = {**case, "cutoffs": [k, l], "statement": statement, "arms": {}}
        for arm, prelude, slate in (
            ("baseline", "", bench.SLATE),
            ("without_library", "", (("finite_reduction", reduced_proof(b,c,z,k,l)),)),
            ("composition", lib, (("finite_reduction", reduced_proof(b,c,z,k,l)),)),
        ):
            name = f"{arm}_{cid}"
            attempts = []
            for label, tactic in slate:
                code = bench.source(statement, tactic, name)
                ok, message = bench.check(lean, prelude + "\n" + code, [name])
                attempts.append({"tactic": label, "accepted": ok, "message": message})
                if ok:
                    proofs[name] = code
                    break
            row["arms"][arm] = {"proved": ok, "attempts": attempts}
        if not case["expected_absent"]:
            if any(a["proved"] for a in row["arms"].values()):
                raise RuntimeError(f"accepted false control {cid}")
            name = f"witness_{cid}"
            stat = f"∃ m n : Nat, {z} ∈ zrSums (zrDigits {b} m) (zrDigits {c} n)"
            witness = bench.source(stat, f"exact ⟨{k}, {l}, by decide⟩", name)
            if not bench.check(lean, witness, [name])[0]:
                raise RuntimeError(f"failed to certify false control {cid}")
            proofs[name] = witness
        cases.append(row)
        print(cid, {arm: a["proved"] for arm, a in row["arms"].items()}, flush=True)
    names = [*LEMMAS, *proofs]
    body = lib + "\n" + "\n".join(proofs.values())
    if not bench.check(lean, body, names, 30)[0]:
        raise RuntimeError("combined certificates did not verify")
    certificate = bench.CONTEXT + "\n" + body + "\n" + "".join(f"#print axioms {x}\n" for x in names)
    return cases, certificate


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    lean = shutil.which(args.lean)
    if not lean:
        p.error("Lean executable not found")
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(rf"\bversion {re.escape(run.VERSION)},", version):
        p.error(f"requires Lean {run.VERSION}")
    cases, cert = evaluate(lean)
    args.out.mkdir(parents=True, exist_ok=False)
    artifact = core.write(args.out, "Certificates.lean", cert.encode())
    summary = {}
    for arm in cases[0]["arms"]:
        summary[arm] = {
            "true_proved": sum(x["expected_absent"] and x["arms"][arm]["proved"] for x in cases),
            "false_accepted": sum(not x["expected_absent"] and x["arms"][arm]["proved"] for x in cases),
            "target_attempts": sum(len(x["arms"][arm]["attempts"]) for x in cases),
        }
    core.write(args.out, "run.json", core.canonical({
        "lean": version, "cases": cases, "summary": summary, "certificate": artifact,
        "sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (FIXTURE, LIBRARY)},
        "budget": {"baseline_cap": len(bench.SLATE), "compositional_cap": 1,
                   "timeout_seconds": bench.TIMEOUT, "heartbeats": 150000},
        "authored_library": True, "trained": False, "full_erdos_statements_executed": 0,
    }))


if __name__ == "__main__":
    main()
