"""Replay frozen textbook hints with one generic, bounded intermediate step."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

from . import textbook_transfer as tb

FINISH = "(first | assumption | rfl | solve_by_elim | (set_option maxHeartbeats 16000 in exact?))"
CONTROL = "Bool.not_not"


def staged(lemma, *, rewrite=True):
    if lemma and not tb.NAME.fullmatch(lemma):
        raise ValueError(f"not a declaration name: {lemma}")
    branches = [FINISH]
    if lemma:
        branches += [f"(apply {lemma} <;> {FINISH})"]
        if rewrite:
            for direction in ("", "← "):
                branches += [
                    f"(rw [{direction}{lemma}] <;> {FINISH})",
                    f"(rw [{direction}{lemma}] at * <;> {FINISH})",
                ]
    branches += [f"(constructor <;> {FINISH})"]
    return "intros\nfirst\n" + "\n".join(f"  | ({cmd}; done)" for cmd in branches)


def run(lean, root, hints, published, workers=2):
    rows = {r["case"]: r for r in tb.source(root)}
    ids = [r["case"] for r in published["matched"]]
    if not ids or len(set(ids)) != len(ids) or set(ids) != set(hints):
        raise ValueError("frozen paired cohort and hints must match")
    first = next(iter(rows.values()))
    canaries = {"admission": ("False", "sorry", "audit_rejected"),
                "positive": ("True", "trivial", "proved")}
    for name, (goal, proof, want) in canaries.items():
        got = tb.check(lean, root, tb.render({**first, "statement": ": " + goal}, proof), True)
        if got["state"] != want:
            raise RuntimeError(f"{name} canary failed: {got}")
    def one(case):
        row = rows[case]
        lemma = hints[case]["lemma"]
        scripts = {
            "ordinary": staged(""),
            "irrelevant": staged(CONTROL),
            "given_no_rewrite": staged(lemma, rewrite=False),
            "given_with_rewrite": staged(lemma),
        }
        verdicts = {}
        for arm, script in scripts.items():
            src = tb.render(row, script)
            verdict = tb.check(lean, root, src, True)
            rec = {"state": verdict["state"]}
            if verdict["state"] == "proved":
                rec.update(axioms=verdict["axioms"], tactic=script)
            verdicts[arm] = rec
        print(case, {k: v["state"] for k, v in verdicts.items()}, flush=True)
        return {"case": case, "family": row["family"], "hint": lemma, "arms": verdicts}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        cases = list(pool.map(one, ids))
    return {
        "benchmark_type": "CPU Lean tactics only; no model inference or weight changes",
        "source_revision": tb.REV,
        "lean": subprocess.check_output([lean, "--version"], text=True).strip(),
        "heartbeats": tb.HEARTBEATS,
        "seconds": tb.SECONDS,
        "counts": {arm: dict(Counter(row["arms"][arm]["state"] for row in cases))
                   for arm in cases[0]["arms"]},
        "trials": cases,
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True)
    p.add_argument("--proofnet", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--workers", type=int, default=2)
    base = Path("experiments/textbook-transfer")
    p.add_argument("--hints", type=Path, default=base / "hints.json")
    p.add_argument("--published", type=Path, default=base / "results.json")
    args = p.parse_args()
    result = run(args.lean, args.proofnet, json.loads(args.hints.read_text()),
                 json.loads(args.published.read_text()), args.workers)
    result["hints_sha256"] = tb.digest(args.hints.read_bytes())
    result["paired_sha256"] = tb.digest(args.published.read_bytes())
    args.out.parent.mkdir(parents=True, exist_ok=True)
    tb.dump(args.out, result)


if __name__ == "__main__":
    main()
