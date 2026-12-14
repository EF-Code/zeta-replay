"""Compare the frozen application arms on six disjoint textbook prompts."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path

from discovery import textbook_transfer as base

SALT = "zeta-textbook-forward-holdout-v1"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proofnet", type=Path, required=True)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=2)
    a = parser.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    root = a.proofnet.resolve()
    experiments = Path(__file__).resolve().parents[1] / "experiments"
    hints_path = experiments / "textbook-forward" / "holdout-hints.json"
    hints = json.loads(hints_path.read_text())
    old = {x["case"] for x in json.loads(
        (experiments / "textbook-transfer" / "cohort.json").read_text())}
    if old & hints.keys():
        raise ValueError("development overlap")
    rows = {r["case"]: r for r in base.source(root, salt=SALT, count=18)}
    if not hints.keys() <= rows.keys():
        raise ValueError("held-out statement missing from the pinned source subset")

    def run(case):
        row, name = rows[case], hints[case]
        record = {"case": case, "family": row["family"], "name": row["name"],
                  "sha256": row["sha256"], "hint": name, "arms": {}}
        record["elaboration"] = base.check(a.lean, root, base.render(row, None), False)
        if record["elaboration"]["state"] != "elaborated":
            print(case, "excluded", flush=True)
            return record
        available = base.check(a.lean, root, row["prelude"] + f"\n#check {name}\n", False)
        record["hint_availability"] = available["state"]
        scripts = {"ordinary": base.render(row, base.applications())}
        if available["state"] == "elaborated":
            scripts.update({
                "directed": base.render(row, base.directed(name)),
                "forward": base.render_forward(row, name),
            })
        for arm, script in scripts.items():
            result = base.check(a.lean, root, script, True)
            if result["state"] == "proved":
                result["certificate"] = script
            record["arms"][arm] = result
        print(case, {k: v["state"] for k, v in record["arms"].items()}, flush=True)
        return record

    with ThreadPoolExecutor(a.workers) as pool:
        trials = list(pool.map(run, sorted(hints)))
    base.dump(a.out / "holdout.json", {
        "source_revision": base.REV, "salt": SALT,
        "hints_sha256": base.digest(hints_path.read_bytes()), "trials": trials,
    })


if __name__ == "__main__":
    main()
