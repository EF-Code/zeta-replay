"""Freeze and compare three bounded hint-application strategies on ProofNet."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import time

from discovery import textbook_fallback as fallback, textbook_transfer as base

SALT = "zeta-proof-state24-v1"
PER_FAMILY = 4
ROOT = Path(__file__).resolve().parents[1]
EXP = ROOT / "experiments"
SUITE = EXP / "textbook-state-search"
METRICS = re.compile(r"zr-search expanded=(\d+) hint_moves=(\d+) residual_moves=(\d+)(?: proof_depth=(\d+) proof_used_hint=(true|false))?")


def cases(root):
    """Select nominees by salted order while excluding every previously scored ID."""
    old = {x["case"] for x in json.loads((EXP / "textbook-transfer" / "cohort.json").read_text())}
    for name in ("holdout-hints", "fallback-fresh-hints"):
        old.update(json.loads((EXP / "textbook-forward" / f"{name}.json").read_text()))
    nominees = json.loads((SUITE / "nominees.json").read_text())
    available = [r for r in base.source(root, salt=SALT, count=22)
                 if r["case"] in nominees and r["case"] not in old]
    if {r["case"] for r in available} != set(nominees):
        raise ValueError("nominee missing or already scored")
    return [(r, nominees[r["case"]]) for r in available]


def freeze(lean, root, workers):
    """Run elaboration and declaration availability checks, never a solver."""
    def eligibility(entry):
        row, names = entry
        entry = {k: row[k] for k in ("case", "name", "family", "sha256")}
        entry["elaboration"] = base.check(lean, root, base.render(row, None), False)["state"]
        if entry["elaboration"] != "elaborated":
            return entry
        for name in names:
            if not base.NAME.fullmatch(name):
                raise ValueError(f"invalid hint {name}")
            if base.check(lean, root, row["prelude"] + f"\n#check {name}\n", False)["state"] == "elaborated":
                entry["hint"] = name
                break
        return entry

    with ThreadPoolExecutor(workers) as pool:
        screened = list(pool.map(eligibility, cases(root)))
    counts = Counter()
    for row in screened:
        row["selected"] = bool("hint" in row and counts[row["family"]] < PER_FAMILY)
        if row["selected"]:
            counts[row["family"]] += 1
    if any(counts[f] != PER_FAMILY for f in base.FAMILIES):
        raise RuntimeError(f"insufficient eligible goals: {dict(counts)}")
    return {"source_revision": base.REV, "salt": SALT,
            "nominees_sha256": base.digest((SUITE / "nominees.json").read_bytes()),
            "cases": screened}


def with_tactics(row):
    # Strip only the declaration file imports. Keep one Lean import before all
    # Mathlib imports, then define both tactics in the isolated source.
    bodies = [(ROOT / "lean" / f).read_text().split("\n", 1)[1]
              for f in ("ForwardApply.lean", "StateSearch.lean")]
    return {**row, "prelude": ("import Lean\n" + row["prelude"] + "\n" +
                               "\n".join(bodies) +
                               "\nset_option linter.unusedTactic false"
                               "\nset_option linter.unreachableTactic false\n")}


def application_phase(result):
    for _, msg in result.get("messages", []):
        m = METRICS.search(msg)
        if m:
            expanded, hints, residuals = map(int, m.groups()[:3])
            out = {"expanded": expanded, "hint_moves": hints, "residual_moves": residuals,
                   "phase": ("solved" if result["state"] == "proved" else
                             "residual_search" if residuals else "no_hint_transition")}
            if m[4] is not None:
                out.update(proof_depth=int(m[4]), proof_used_hint=m[5] == "true")
            return out
    return {"phase": "unobserved"}


def run(lean, root, picked, workers):
    by_id = {r["case"]: (r, n) for r, n in cases(root)}
    if (picked["source_revision"] != base.REV or picked["salt"] != SALT or
        picked["nominees_sha256"] != base.digest((SUITE / "nominees.json").read_bytes())):
        raise ValueError("frozen manifest does not match nominee source")
    selected = [x for x in picked["cases"] if x["selected"]]
    counts = Counter(x["family"] for x in selected)
    if counts != Counter({f: PER_FAMILY for f in base.FAMILIES}):
        raise ValueError("expected exactly four frozen goals per textbook")

    def score(entry):
        row, names = by_id[entry["case"]]
        name = entry["hint"]
        if row["sha256"] != entry["sha256"] or name not in names:
            raise ValueError(f"frozen case or hint drift: {entry['case']}")
        def check(src, seconds, *, details=False):
            start = time.monotonic()
            verdict = base.check(lean, root, src, True, seconds=seconds, include_messages=details)
            verdict["elapsed_s"] = round(time.monotonic() - start, 3)
            return verdict
        def audit(src, *, details=False):
            v = check(src, base.SECONDS, details=details)
            if v["state"] == "proved":
                v["certificate"] = src
            return v
        # Counterbalance process order, preserving the same logical arms.
        builders = [
            ("fallback", lambda: fallback.score(row, name, check)),
            ("aesop", lambda: audit(base.render(row, f"""first
  | (intros; aesop (add 50% forward {name}, 50% apply {name}); done)
  | (intros; aesop (add 50% apply {name}); done)"""))),
            ("state_search", lambda: audit(base.render(with_tactics(row), f"zr_search {name}"), details=True)),
        ]
        shift = int(row["sha256"][:2], 16) % len(builders)
        arms = {k: build() for k, build in builders[shift:] + builders[:shift]}
        arms["state_search"]["application_diagnostic"] = application_phase(arms["state_search"])
        print(row["case"], {k: r["state"] for k, r in arms.items()}, flush=True)
        return {**entry, "arms": arms}

    with ThreadPoolExecutor(workers) as pool:
        return list(pool.map(score, selected))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True)
    p.add_argument("--proofnet", required=True, type=Path)
    p.add_argument("--frozen", required=True, type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--freeze", action="store_true")
    a = p.parse_args()
    if a.freeze:
        base.dump(a.frozen, freeze(a.lean, a.proofnet.resolve(), a.workers))
        return
    if a.out is None:
        p.error("--out required for scoring")
    picked = json.loads(a.frozen.read_text())
    results = run(a.lean, a.proofnet.resolve(), picked, a.workers)
    base.dump(a.out, {"manifest_sha256": base.digest(a.frozen.read_bytes()), "trials": results})


if __name__ == "__main__":
    main()
