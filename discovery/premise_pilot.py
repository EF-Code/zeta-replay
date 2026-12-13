"""Frozen exploratory premise-selection test in Lean."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from discovery import erdos_bench as gate, recursive as core, run

HERE = Path(__file__).with_name("premise")
TOKEN = re.compile(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*|\d+|[+≤<∈=¬*]")
BUDGET = 3
CANARY = "sorry"


def top_level_split(source, delimiter):
    levels = 0
    start = 0
    items = []
    for i, c in enumerate(source):
        if c in "([{":
            levels += 1
        elif c in ")]}":
            levels -= 1
        elif levels == 0 and c == delimiter:
            items.append(source[start:i])
            start = i + 1
    return items + [source[start:]]


def conclusion(source):
    if source.strip().startswith("∀"):
        source = ",".join(top_level_split(source, ",")[1:])
    return top_level_split(source, "→")[-1].strip()


def tokens(source):
    return tuple(t for t in TOKEN.findall(source) if len(t) != 1 or not t.isalpha())


def overlap(a, b):
    a, b = set(a), set(b)
    return len(a & b) / max(1, len(a | b))


def ordered(goal, catalog, policy):
    """Rank published statements only; never inspect proof bodies or Lean outcomes."""
    target = tokens(conclusion(goal))
    gross = tokens(goal)
    def key(item):
        name, stat = item
        broad = overlap(gross, tokens(stat))
        tail = tokens(conclusion(stat))
        directed = (target == tail, overlap(target, tail))
        scores = (0,) if policy == "fixed" else (broad,) if policy == "lexical" else (*directed, broad)
        return (*(-x for x in scores), hashlib.sha256(name.encode()).hexdigest())
    return [name for name, _ in sorted(catalog, key=key)]


def execute(lean):
    catalog = json.loads((HERE / "catalog.json").read_text())
    targets = json.loads((HERE / "goals.json").read_text())
    definitions = "".join(gate.source(row["statement"], row["proof"], row["id"]) for row in catalog)
    names = [row["id"] for row in catalog]
    library = [(r["id"], r["statement"]) for r in catalog]
    if not gate.check(lean, definitions, names, 30)[0]:
        _, reason = gate.check(lean, definitions, names, 30)
        raise RuntimeError(f"invalid catalog: {reason}")
    if gate.check(lean, gate.source("False", CANARY, "proof_gate_canary"), ["proof_gate_canary"])[0]:
        raise RuntimeError("unsound checker")
    arms = ("fixed", "lexical", "conclusion")
    cases, proofs = [], {}
    for goal in targets:
        # Verify references separately before trying any candidate. The ranker and
        # checker in each arm receive neither a reference nor a success label.
        goal_text, case = goal["statement"], goal["id"]
        reference = gate.source(goal_text, goal["reference"], "reference_" + case)
        ok, reason = gate.check(lean, reference, ["reference_" + case])
        if not ok:
            raise RuntimeError(f"invalid target reference {case}: {reason}")
        outcomes = {}
        records = {}
        for arm in arms:
            attempts = []
            shortlist = ordered(goal_text, library, arm)[:BUDGET]
            for i, name in enumerate(shortlist, 1):
                if name not in outcomes:
                    script = f"intros; apply {name} <;> assumption"
                    name_of_proof = f"proof_{case}_{name}"
                    code = gate.source(goal_text, script, name_of_proof)
                    outcomes[name] = gate.check(lean, definitions + code, [name_of_proof])
                    if outcomes[name][0]:
                        proofs[name_of_proof] = code
                ok, reason = outcomes[name]
                attempts.append({"premise": name, "accepted": ok, "message": reason})
                if ok:
                    break
            records[arm] = {"shortlist": shortlist, "attempts": attempts, "proved": ok}
        cases.append({"id": case, "family":goal["family"], "statement": goal_text, "arms": records})
        print(case, {arm: (r["proved"], len(r["attempts"])) for arm, r in records.items()}, flush=True)
    if not gate.check(lean, definitions + "".join(proofs.values()), list(proofs), 30)[0]:
        raise RuntimeError("final certificate batch did not verify")
    aggregate = {}
    for arm in arms:
        aggregate[arm] = {
            "solved_at_1": sum(r["arms"][arm]["attempts"][0]["accepted"] for r in cases),
            "solved_at_3": sum(r["arms"][arm]["proved"] for r in cases),
            "logical_attempts": sum(len(r["arms"][arm]["attempts"]) for r in cases),
            "solved_by_family": dict(Counter(r["family"] for r in cases if r["arms"][arm]["proved"])),
        }
    certificate = gate.CONTEXT + "\n" + definitions + "".join(proofs.values())
    certificate += "\n" + "".join(f"#print axioms {n}\n" for n in [*names, *proofs])
    return cases, aggregate, certificate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error("Lean executable not found")
    lean = os.path.abspath(lean)
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(rf"\bversion {re.escape(run.VERSION)},", version):
        parser.error(f"requires Lean {run.VERSION}")
    cases, summary, certificate = execute(lean)
    args.out.mkdir(exist_ok=False, parents=True)
    artifact = core.write(args.out, "Certificates.lean", certificate.encode())
    core.write(args.out, "run.json", core.canonical({
        "lean": version, "case_count": len(cases), "cases": cases, "summary": summary,
        "certificate": artifact, "attempt_cap": BUDGET, "timeout_seconds": gate.TIMEOUT,
        "heartbeats": 150000, "trained": False, "holdout": "frozen development pilot",
        "input_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                         for p in [Path(__file__), HERE / "catalog.json", HERE / "goals.json"]},
    }))


if __name__ == "__main__":
    main()
