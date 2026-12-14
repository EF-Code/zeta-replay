"""Run Lean's native exact? control at the frozen textbook proof budget."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path

from discovery import textbook_transfer as base
from discovery.textbook_width import write_checkpoint


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True)
    for k in ("proofnet", "manifest", "out"):
        p.add_argument("--" + k, type=Path, required=True)
    p.add_argument("--workers", type=int, default=3)
    a = p.parse_args()
    root = a.proofnet.resolve()
    rows = {r["case"]: r for r in base.source(root, count=10_000)}
    manifest = json.loads(a.manifest.read_text())

    def attempt(item):
        row = rows[item["case"]]
        if row["sha256"] != item["sha256"]:
            raise ValueError(f"statement drift: {item['case']}")
        return base.check(a.lean, root, base.render(row, "intros\nexact?"),
                          True, include_messages=True)

    verdicts = {}
    with ThreadPoolExecutor(a.workers) as pool:
        jobs = {pool.submit(attempt, item): item["case"] for item in manifest["goals"]}
        for finished in as_completed(jobs):
            key = jobs[finished]
            verdicts[key] = finished.result()
            write_checkpoint(a.out, verdicts)
            print(key, verdicts[key]["state"], flush=True)


if __name__ == "__main__":
    main()
