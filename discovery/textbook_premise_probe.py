"""Replace the fixed named premise with a type-symbol ranker, without training."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import time

from discovery import textbook_state_search as study, textbook_transfer as base


def ranked_names(messages):
    for _, msg in messages:
        if m := re.search(r"zr-retrieval top=\[([^\]]+)\]", msg):
            return [name.strip() for name in m[1].split(",") if name.strip()]
    return []


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True)
    p.add_argument("--proofnet", type=Path, required=True)
    p.add_argument("--frozen", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--workers", type=int, default=5)
    p.add_argument("--control", action="store_true", help="replace the named lemma with True.intro")
    a = p.parse_args()
    root = a.proofnet.resolve()
    frozen = json.loads(a.frozen.read_text())
    source = {r["case"]: r for r, _ in study.cases(root)}
    _, ranker = (study.ROOT / "lean" / "PremiseRank.lean").read_text().split("\n", 1)

    def attempt(x):
        row = source[x["case"]]
        if row["sha256"] != x["sha256"]:
            raise ValueError(f"source drift: {row['case']}")
        row = study.with_tactics(row)
        if a.control:
            script = base.render(row, "zr_search True.intro")
        else:
            row["prelude"] += "\n" + ranker
            script = base.render(row, "zr_retrieved_search")
        start = time.monotonic()
        verdict = base.check(a.lean, root, script, True, include_messages=True)
        verdict["elapsed_s"] = round(time.monotonic() - start, 3)
        matches = ranked_names(verdict.get("messages", []))
        if verdict["state"] == "proved":
            verdict["certificate"] = script
        diag = study.application_phase(verdict)
        print(row["case"], verdict["state"], matches[0] if matches else "", flush=True)
        return {**x, "ranked_names": matches,
                "application_diagnostic": diag, "verdict": verdict}

    with ThreadPoolExecutor(a.workers) as pool:
        trials = list(pool.map(attempt, (x for x in frozen["cases"] if x["selected"])))
    base.dump(a.out, {"manifest_sha256": base.digest(a.frozen.read_bytes()),
                      "mode": "irrelevant_closed_fact" if a.control else "imported_theorem_type_rank",
                      "trials": trials})


if __name__ == "__main__":
    main()
