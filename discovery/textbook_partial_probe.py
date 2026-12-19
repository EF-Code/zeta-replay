"""Retrospective single-case demonstration of partial suggestion replay."""
import argparse
import re
from pathlib import Path

from . import textbook_transfer as tb

SIMPLE = re.compile(r"(?m)^\s*\[apply\] refine ([\w'.]+) \?_\s*$")


def simple_candidates(result, limit=4):
    """Retain only a single name, never execute emitted tactic text."""
    names = dict.fromkeys(
        match[1] for severity, msg in result.get("messages", ())
        if severity == "information"
        for match in SIMPLE.finditer(msg)
        if tb.NAME.fullmatch(match[1])
    )
    return list(names)[:limit]


def probe(lean, root, budget=4):
    row = next(r for r in tb.source(root) if r["case"] == "proofnet-30")
    row["prelude"] = "import Mathlib.GroupTheory.OrderOfElement\nimport Mathlib.Data.Nat.Prime.Basic"
    rewrite = "rw [← orderOf_dvd_iff_pow_eq_one]"
    raw = tb.check(lean, root, tb.render(row, rewrite + "\napply?"), True)
    # apply? may admit its exploratory result; only an independent replay can
    # count. The suggestion stage itself is never promoted to a proof.
    candidates = simple_candidates(raw, budget)
    verdicts = []
    for name in candidates:
        tactic = f"{rewrite}\napply {name} <;> (first | assumption | rfl | decide)"
        result = tb.check(lean, root, tb.render(row, tactic), True)
        verdicts.append({"name": name, "tactic": tactic, "state": result["state"],
                         "axioms": result.get("axioms")})
        if result["state"] == "proved":
            break
    return {"case": row["case"], "preset": "minimal pinned imports; retrospective control",
            "source_revision": tb.REV, "suggestion_state": raw["state"],
            "candidates": candidates, "replays": verdicts}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True)
    p.add_argument("--proofnet", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    a = p.parse_args()
    receipt = probe(a.lean, a.proofnet.resolve())
    tb.dump(a.out, receipt)
    print(receipt)


if __name__ == "__main__":
    main()
