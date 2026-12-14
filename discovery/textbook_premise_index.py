"""Measure a semantics-preserving premise index on the frozen 24-goal cohort."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import re
import subprocess
import time

from discovery import textbook_premise_probe as probe
from discovery import textbook_state_search as study
from discovery import textbook_transfer as base

MATHLIB_REV = "5ed2965256430c3649e86755f9576b54eca72435"
TIMING = re.compile(r"zr-rank raw_heartbeats=(\d+) elapsed_ns=(\d+)")
PROBES = {"scan": "zr_rank_report", "index": "zr_index_rank_report"}
SOLVERS = {"scan": "zr_retrieved_search", "index": "zr_indexed_search"}


def parse_rank(messages):
    matches = [TIMING.search(msg) for _, msg in messages]
    match = next((m for m in matches if m is not None), None)
    return {
        "ranked_names": probe.ranked_names(messages),
        "rank_raw_heartbeats": int(match[1]) if match else None,
        "rank_elapsed_ns": int(match[2]) if match else None,
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True)
    p.add_argument("--proofnet", type=Path, required=True)
    p.add_argument("--frozen", type=Path, default=study.SUITE / "frozen.json")
    p.add_argument("--index", type=Path, required=True, help="fresh local output directory")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--build-only", action="store_true")
    p.add_argument("--probe-seconds", type=int, default=180)
    p.add_argument("--checkpoints", type=Path, help="fresh directory for completed pairs")
    a = p.parse_args()

    root = a.proofnet.resolve()
    index = a.index.resolve()
    rev = subprocess.check_output(
        ["git", "-C", str(root / ".lake/packages/mathlib"), "rev-parse", "HEAD"], text=True
    ).strip()
    if rev != MATHLIB_REV:
        raise ValueError(f"expected Mathlib {MATHLIB_REV}, got {rev}")
    frozen = json.loads(a.frozen.read_text())
    entries = [x for x in frozen["cases"] if x["selected"]]
    rows = {r["case"]: r for r, _ in study.cases(root)}
    if len(entries) != 24 or len({x["case"] for x in entries}) != 24:
        raise ValueError("expected 24 distinct frozen goals")
    import_lists = {tuple(line for line in rows[x["case"]]["prelude"].splitlines()
                          if line.startswith("import ")) for x in entries}
    if len(import_lists) != 1:
        raise ValueError("each distinct import set needs its own index")
    _, body = (study.ROOT / "lean" / "PremiseRank.lean").read_text().split("\n", 1)
    for x in entries:
        if rows[x["case"]]["sha256"] != x["sha256"]:
            raise ValueError(f"statement drift: {x['case']}")
    start = time.monotonic()
    build_source = study.with_tactics({"prelude": "\n".join(next(iter(import_lists)))})["prelude"]
    build = base.check(a.lean, root, build_source + "\n" + body +
                       "\nset_option maxHeartbeats 0\n" +
                       f"#zr_build_index {json.dumps(str(index), ensure_ascii=False)}\n",
                       False, seconds=180, include_messages=True)
    # The non-audited checker returns no info for a successful build.
    if build["state"] != "elaborated" or not (index / "stamp").is_file():
        raise RuntimeError(f"index build failed: {build}")
    build_meta = dict(elapsed_s=round(time.monotonic() - start, 3),
                      files=sum(f.is_file() for f in index.iterdir()),
                      bytes=sum(f.stat().st_size for f in index.iterdir() if f.is_file()),
                      stamp=(index / "stamp").read_text())
    print("built", build_meta, flush=True)
    if a.build_only:
        return
    os.environ["ZETA_PREMISE_INDEX"] = str(index)
    if a.checkpoints:
        a.checkpoints.mkdir(parents=True, exist_ok=False)

    def attempt(x):
        row = study.with_tactics(rows[x["case"]])
        row["prelude"] += "\n" + body
        order = list(PROBES)
        if int(x["sha256"][:2], 16) % 2:
            order.reverse()
        ranks, attempts = {}, {}
        for arm in order:
            # Only ranking is measured uncapped. done deliberately leaves an error.
            script = base.render(row, PROBES[arm] + "\ndone", heartbeats=0)
            checked = base.check(a.lean, root, script, True, seconds=a.probe_seconds,
                                 include_messages=True)
            ranks[arm] = parse_rank(checked.get("messages", []))
            if ranks[arm]["rank_raw_heartbeats"] is None:
                raise RuntimeError(f"{x['case']} {arm}: missing probe: {checked}")
        if ranks["scan"]["ranked_names"] != ranks["index"]["ranked_names"]:
            raise RuntimeError(f"rank disagreement: {x['case']} {ranks}")
        for arm in reversed(order):
            script = base.render(row, SOLVERS[arm])
            start = time.monotonic()
            verdict = base.check(a.lean, root, script, True, include_messages=True)
            verdict["elapsed_s"] = round(time.monotonic() - start, 3)
            if verdict["state"] == "proved":
                verdict["certificate"] = script
            verdict["application_diagnostic"] = study.application_phase(verdict)
            attempts[arm] = verdict
        print(x["case"], ranks["scan"]["rank_raw_heartbeats"] // 1000,
              ranks["index"]["rank_raw_heartbeats"] // 1000,
              {arm: v["state"] for arm, v in attempts.items()}, flush=True)
        result = {**x, "ranks": ranks, "attempts": attempts}
        if a.checkpoints:
            path = a.checkpoints / f"{x['case']}.json"
            pending = path.with_suffix(".tmp")
            base.dump(pending, result)
            pending.replace(path)
        return result

    with ThreadPoolExecutor(a.workers) as pool:
        futures = {pool.submit(attempt, x): x["case"] for x in entries}
        by_case, errors = {}, {}
        for future in as_completed(futures):
            case = futures[future]
            try:
                by_case[case] = future.result()
            except Exception as err:
                errors[case] = str(err)
                print(case, errors[case], flush=True)
        if errors:
            raise RuntimeError(f"incomplete cohort: {errors}")
        result = [by_case[x["case"]] for x in entries]
    base.dump(a.out, {"manifest_sha256": base.digest(a.frozen.read_bytes()),
                      "mathlib_revision": rev, "index_build": build_meta, "trials": result})


if __name__ == "__main__":
    main()
