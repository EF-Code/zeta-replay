"""Prospectively compare native exact, top-one retrieval, and a capped portfolio."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import subprocess
from threading import Lock

from discovery import textbook_premise_index as index
from discovery import textbook_shortlist as shortlist
from discovery import textbook_state_search as search
from discovery import textbook_transfer as base
from discovery import textbook_width as width

SALT = "zr-native-retrieval-portfolio-holdout-v1"
OLD = width.OLD + ("textbook-width/frozen.json",)
QUOTAS = dict(Artin=1, Axler=0, Dummit=2, Herstein=2, Munkres=2, Rudin=2)
ARMS = {"exact": "intros\nexact?", "rank_one": "zr_bounded_one", "portfolio": "zr_portfolio"}


def arm_order(sha):
    arms = tuple(ARMS)
    shift = int(sha[:2], 16) % len(arms)
    return arms[shift:] + arms[:shift]


def summary(manifest, cases):
    names = {g["case"] for g in manifest["goals"]}
    if names != set(cases) or any(set(r["arms"]) != set(ARMS) for r in cases.values()):
        raise ValueError("incomplete matched comparison")
    counts = {arm: dict(Counter(r["arms"][arm]["state"] for r in cases.values())) for arm in ARMS}
    pairs = {}
    for other in ("exact", "rank_one"):
        gains, losses = [], []
        for key, row in sorted(cases.items()):
            arms = row["arms"]
            gain = arms["portfolio"]["state"] == "proved"
            old = arms[other]["state"] == "proved"
            if gain and not old:
                gains.append(key)
            elif old and not gain:
                losses.append(key)
        pairs[other] = dict(gained=gains, lost=losses)
    return dict(n=len(cases), counts=counts, portfolio_vs=pairs)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True)
    for k in ("proofnet", "index", "manifest", "out"):
        p.add_argument("--" + k, required=True, type=Path)
    p.add_argument("--workers", default=3, type=int)
    a = p.parse_args()
    root = a.proofnet.resolve()
    rev = subprocess.check_output(["git", "-C", root / ".lake/packages/mathlib",
                                   "rev-parse", "HEAD"], text=True).strip()
    if rev != index.MATHLIB_REV:
        raise ValueError(f"Mathlib revision mismatch: {rev}")
    p0 = base.check(a.lean, root, base.IMPORTS + "\nexample : True := trivial\n", False)
    if p0["state"] != "elaborated":
        raise RuntimeError(p0)
    rows, old = shortlist.source(root, salt=SALT, old_paths=OLD)
    body = (search.ROOT / "lean" / "PremiseRank.lean").read_text().split("\n", 1)[1]
    env = search.with_tactics({"prelude": base.IMPORTS})["prelude"] + "\n" + body

    def elaborate(row):
        return base.check(a.lean, root, base.render(row, None), False)

    def build():
        r = base.check(a.lean, root, env + "\nset_option maxHeartbeats 0\n"
                       + f"#zr_build_index {json.dumps(str(a.index.resolve()))}\n",
                       False, seconds=180)
        if r["state"] != "elaborated" or not (a.index / "stamp").is_file():
            raise RuntimeError(r)

    with ThreadPoolExecutor(1) as build_pool:
        pending_index = build_pool.submit(build)
        if a.manifest.exists():
            manifest = json.loads(a.manifest.read_text())
        else:
            prefetch = [r for f, n in QUOTAS.items() if n
                        for r in [r for k, r in rows.items() if k not in old and r["family"] == f][:n + 1]]
            with ThreadPoolExecutor(a.workers) as pool:
                jobs = {r["case"]: pool.submit(elaborate, r) for r in prefetch}
                manifest = width.freeze(rows, old, lambda r: (
                    jobs[r["case"]].result() if r["case"] in jobs else elaborate(r)),
                    salt=SALT, quotas=QUOTAS)
        width.validate(manifest, rows, old, salt=SALT, quotas=QUOTAS)
        if not a.manifest.exists():
            width.write_checkpoint(a.manifest, manifest)
        print("frozen", len(manifest["goals"]), manifest["shortfalls"], flush=True)
        pending_index.result()
    os.environ["ZETA_PREMISE_INDEX"] = str(a.index.resolve())
    metadata = dict(
        manifest_sha256=base.digest(a.manifest.read_bytes()),
        driver_sha256=base.digest(Path(__file__).read_bytes()),
        engine_sha256=base.digest(env.encode()),
        lean_version=subprocess.check_output([a.lean, "--version"], text=True).strip(),
        arms=ARMS, max_heartbeats=base.HEARTBEATS, wall_seconds=base.SECONDS,
        workers=a.workers)
    results = {}
    if a.out.exists():
        saved = json.loads(a.out.read_text())
        if saved["metadata"] != metadata:
            raise ValueError("checkpoint metadata drift")
        results = saved["cases"]
        expected = {r["case"]: arm_order(r["sha256"]) for r in manifest["goals"]}
        for k, v in results.items():
            order = expected.get(k)
            if order is None or tuple(v["order"]) != order or set(v["arms"]) != set(order[:len(v["arms"])]):
                raise ValueError(f"{k}: invalid resume order")
    lock = Lock()

    def trial(item):
        key = item["case"]
        order = arm_order(item["sha256"])
        with lock:
            arms = dict(results.get(key, {}).get("arms", {}))
        for arm in order:
            if arm in arms:
                continue
            row = rows[key]
            if arm != "exact":
                row = search.with_tactics(row)
                row["prelude"] += "\n" + body
            checked = base.check(a.lean, root, base.render(row, ARMS[arm]), True, include_messages=True)
            if any("unexpected token" in msg or "Unknown tactic" in msg
                   for severity, msg in checked.get("messages", []) if severity == "error"):
                raise RuntimeError(f"{key}/{arm}: harness syntax error: {checked}")
            arms[arm] = checked
            with lock:
                results[key] = dict(order=order, arms=dict(arms))
                width.write_checkpoint(a.out, dict(metadata=metadata, cases=results))
            print(key, arm, checked["state"], flush=True)

    with ThreadPoolExecutor(a.workers) as pool:
        for job in as_completed([pool.submit(trial, item) for item in manifest["goals"]]):
            job.result()
    width.write_checkpoint(a.out.with_name("summary.json"), summary(manifest, results))


if __name__ == "__main__":
    main()
