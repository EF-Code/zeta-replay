"""Measure bounded ranking against a saved exact textbook shortlist."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path

from discovery import textbook_premise_index as index
from discovery import textbook_state_search as search
from discovery import textbook_transfer as base
from discovery import textbook_width import write_checkpoint


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("proofnet", "index", "manifest", "baseline", "out"):
        p.add_argument("--" + key, required=True, type=Path)
    p.add_argument("--lean", required=True)
    p.add_argument("--workers", type=int, default=2)
    a = p.parse_args()
    root = a.proofnet.resolve()
    os.environ["ZETA_PREMISE_INDEX"] = str(a.index.resolve())
    manifest = json.loads(a.manifest.read_text())
    baselines = json.loads(a.baseline.read_text())
    if baselines["manifest_sha256"] != base.digest(a.manifest.read_bytes()):
        raise ValueError("baseline cohort digest mismatch")
    declarations = {r["case"]: r for r in base.source(root, count=10_000)}
    body = (search.ROOT / "lean" / "PremiseRank.lean").read_text().split("\n", 1)[1]
    cases = {r["case"]: r for r in manifest["goals"]}
    if set(cases) != set(baselines["cases"]):
        raise ValueError("baseline does not contain the complete cohort")

    def run(key):
        row = declarations[key]
        if row["sha256"] != cases[key]["sha256"]:
            raise ValueError(f"{key}: source drift")
        row = search.with_tactics(row)
        row["prelude"] += "\n" + body
        script = base.render(row, "zr_bounded_rank_six\ndone", heartbeats=0)
        verdict = base.check(a.lean, root, script, True, seconds=90, include_messages=True)
        bounded = index.parse_rank(verdict.get("messages", []))
        if bounded["rank_raw_heartbeats"] is None:
            raise RuntimeError((key, verdict))
        arms = baselines["cases"][key]["arms"]
        old = [arms[str(w)] for w in (6, 3, 1) if arms[str(w)]["rank_raw_heartbeats"] is not None]
        if not old:
            raise RuntimeError(f"{key}: no reference ranking completed")
        if any(v["ranked_names"] != bounded["ranked_names"] for v in old):
            raise RuntimeError(f"{key}: ranking drift")
        return {"bounded": bounded, "reference": {
            k: old[0][k] for k in ("rank_raw_heartbeats", "ranked_names")}}

    scores = {}
    with ThreadPoolExecutor(a.workers) as ex:
        jobs = {ex.submit(run, k): k for k in cases}
        for future in as_completed(jobs):
            key = jobs[future]
            scores[key] = future.result()
            write_checkpoint(a.out, scores)
            print(key, scores[key]["bounded"]["rank_raw_heartbeats"], flush=True)


if __name__ == "__main__":
    main()
