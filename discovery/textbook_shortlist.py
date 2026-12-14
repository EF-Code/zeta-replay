"""Freeze a fresh ProofNet cohort and isolate shortlist width from reranking."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from difflib import SequenceMatcher
import json
import os
from pathlib import Path
import re
import subprocess
import time

from discovery import textbook_premise_index as index
from discovery import textbook_state_search as prior
from discovery import textbook_transfer as base

SUITE = prior.EXP / "textbook-shortlist"
SALT = "zr-textbook-shortlist-v1"
PER_FAMILY = 4
SIMILARITY = 0.93
ARMS = {
    "one": "zr_indexed_search",
    "three": "zr_indexed_top_three",
    "probed": "zr_indexed_probe_three",
}
OLD = (
    "textbook-transfer/cohort.json",
    "textbook-forward/holdout-hints.json",
    "textbook-forward/fallback-fresh-hints.json",
    "textbook-state-search/frozen.json",
    "textbook-state-search/nominees.json",
)
LATE_SUITE = prior.EXP / "textbook-residual-retrieval"
LATE_PER_FAMILY = {f: (1 if f == "Axler" else 3) for f in base.FAMILIES}
LATE_SALT = "zr-residual-retrieval-v2"
LATE_OLD = OLD + ("textbook-shortlist/frozen.json",
                  "textbook-residual-retrieval/retired-screen.json")
LATE_ARMS = {"one": "zr_indexed_search", "late": "zr_indexed_residual"}
LATE_DETAILS = re.compile(
    r"late_status=(\w+) late_name=(\S+) late_depth=(\d+) late_raw_heartbeats=(\d+)"
    r" late_moves=(\d+)(?: proof_used_late=(true|false))?"
)
DETAILS = re.compile(
    r"first_useful_rank=(\d+) probes_useful=(\d+) reused=(\d+) order=(\[[\d,\s]*\])"
    r" probe_raw_heartbeats=(\d+) search_raw_heartbeats=(\d+)"
)
TOKENS = re.compile(r"[\w']+|[^\s]", re.UNICODE)
BINDER = re.compile(r"[({\[]\s*((?:[A-Za-z][\w']*\s+)*[A-Za-z][\w']*)\s*:(?!=)")


def fingerprint(stmt):
    """Conservative lexical screen, not a claim of mathematical disjointness."""
    names = {}
    for m in BINDER.finditer(stmt):
        for n in m[1].split():
            if n not in names:
                names[n] = f"<binder:{len(names)}>"
    return tuple(names.get(t, t) for t in TOKENS.findall(stmt))


def exercise_root(name):
    return re.sub(r"(?<=\d)[a-z]+$", "", name)


def overlapping(row, ref):
    if exercise_root(row["name"]) == exercise_root(ref["name"]):
        return True
    a, b = row["fingerprint"], ref["fingerprint"]
    if a == b:
        return True
    if len(a) < 16 or len(b) < 16 or 2 * min(len(a), len(b)) / (len(a) + len(b)) < SIMILARITY:
        return False
    return SequenceMatcher(None, a, b, autojunk=False).ratio() >= SIMILARITY


def manifest_ids(data):
    """Collect case IDs from legacy maps and both manifest schemas."""
    if isinstance(data, list):
        return {x["case"] for x in data}
    records = set()
    for key in ("cases", "goals", "screening"):
        if key in data:
            records.update(manifest_ids(data[key]))
    return records | {k for k in data if re.fullmatch(r"proofnet-\d+", k)}


def source(root, *, salt=SALT, old_paths=OLD):
    rows = {
        row["case"]: {**row, "fingerprint": fingerprint(row["statement"])}
        for row in base.source(root, salt=salt, count=10000)
        if tuple(l for l in row["prelude"].splitlines() if l.startswith("import ")) ==
        tuple(base.IMPORTS.splitlines())
    }
    old = set()
    for name in old_paths:
        data = json.loads((prior.EXP / name).read_text())
        old.update(manifest_ids(data))
    return rows, old


def freeze(root, lean, workers, *, salt=SALT, old_paths=OLD, per_family=PER_FAMILY):
    rows, old = source(root, salt=salt, old_paths=old_paths)
    checked, accepted = [], []
    references = [rows[k] for k in sorted(old & rows.keys())]
    for family in base.FAMILIES:
        work = iter(row for row in rows.values() if row["family"] == family and row["case"] not in old)
        target = per_family[family] if isinstance(per_family, dict) else per_family
        need = target
        while need:
            batch = []
            while len(batch) < need:
                row = next(work, None)
                if row is None:
                    raise ValueError(f"not enough eligible rows in {family}")
                duplicate = next((r["case"] for r in references + accepted + batch if overlapping(row, r)), None)
                if duplicate:
                    checked.append({"case": row["case"], "duplicate_of": duplicate})
                else:
                    batch.append(row)
            def elaborate(r):
                return base.check(lean, root, base.render(r, None), False)["state"]
            with ThreadPoolExecutor(workers) as pool:
                for row, state in zip(batch, pool.map(elaborate, batch), strict=True):
                    checked.append({"case": row["case"], "elaboration": state})
                    if state == "elaborated":
                        accepted.append(row)
                        need -= 1
            print(f"{family}: {target - need}/{target} frozen", flush=True)
    return {
        "source_revision": base.REV, "mathlib_revision": index.MATHLIB_REV, "salt": salt,
        "prior_case_count": len(old), "screening": checked,
        "goals": [{k: r[k] for k in ("case", "name", "family", "sha256")} for r in accepted],
    }


def validate_frozen(manifest, rows, old, *, salt=SALT, per_family=PER_FAMILY):
    if (manifest["source_revision"], manifest["mathlib_revision"], manifest["salt"]) != (
        base.REV, index.MATHLIB_REV, salt
    ):
        raise ValueError("manifest revision drift")
    goals = manifest["goals"]
    if Counter(x["family"] for x in goals) != Counter(per_family if isinstance(per_family, dict) else {f: per_family for f in base.FAMILIES}):
        raise ValueError("invalid cohort balance")
    references = [rows[k] for k in sorted(old & rows.keys())]
    for x in goals:
        r = rows[x["case"]]
        if (x["case"] in old or any(r[k] != x[k] for k in x) or
                any(overlapping(r, ref) for ref in references)):
            raise ValueError(f"held-out source or disjointness drift: {x['case']}")
        references.append(r)


def diagnostic(verdict):
    out = prior.application_phase(verdict)
    for _, msg in verdict.get("messages", []):
        if m := DETAILS.search(msg):
            out.update(first_useful_rank=int(m[1]) or None, probes_useful=int(m[2]),
                       reused=int(m[3]), shortlist_order=json.loads(m[4]),
                       probe_raw_heartbeats=int(m[5]), search_raw_heartbeats=int(m[6]))
        if m := LATE_DETAILS.search(msg):
            out.update(late_status=m[1], late_name=m[2] if m[2] != "-" else None,
                       late_depth=int(m[3]), late_raw_heartbeats=int(m[4]),
                       late_moves=int(m[5]), proof_used_late=(
                         m[6] == "true" if m[6] is not None else None))
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True)
    p.add_argument("--proofnet", type=Path, required=True)
    p.add_argument("--frozen", type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--index", type=Path, required=True)
    p.add_argument("--reuse-index", action="store_true")
    p.add_argument("--checkpoints", type=Path)
    p.add_argument("--workers", type=int, default=6)
    p.add_argument("--freeze", action="store_true")
    p.add_argument("--residual", action="store_true", help="test one later premise lookup")
    p.add_argument("--top-two-diagnostic", action="store_true",
                   help="run only the fixed width-two post hoc control")
    a = p.parse_args()
    if a.top_two_diagnostic and (not a.residual or a.freeze):
        p.error("--top-two-diagnostic requires --residual and a frozen cohort")
    suite, salt, old_paths, methods = (
        (LATE_SUITE, LATE_SALT, LATE_OLD, LATE_ARMS)
        if a.residual else (SUITE, SALT, OLD, ARMS)
    )
    if a.top_two_diagnostic:
        methods = {"two": "zr_indexed_top_two"}
    per_family = LATE_PER_FAMILY if a.residual else PER_FAMILY
    a.frozen = a.frozen or suite / "frozen.json"
    a.out = a.out or suite / "results.json"
    root = a.proofnet.resolve()
    rev = subprocess.check_output(
        ["git", "-C", str(root / ".lake/packages/mathlib"), "rev-parse", "HEAD"], text=True
    ).strip()
    if rev != index.MATHLIB_REV:
        raise ValueError(f"expected Mathlib {index.MATHLIB_REV}, got {rev}")

    if a.freeze:
        if a.frozen.exists():
            raise ValueError("freeze requires an unused manifest path")
        base.dump(a.frozen, freeze(root, a.lean, a.workers, salt=salt, old_paths=old_paths, per_family=per_family))
        return

    rows, old = source(root, salt=salt, old_paths=old_paths)
    manifest = json.loads(a.frozen.read_text())
    validate_frozen(manifest, rows, old, salt=salt, per_family=per_family)
    index_path = a.index.resolve()
    _, ranker = (prior.ROOT / "lean/PremiseRank.lean").read_text().split("\n", 1)
    skeleton = prior.with_tactics({"prelude": base.IMPORTS})["prelude"] + "\n" + ranker
    start = time.monotonic()
    if not a.reuse_index:
        build = base.check(a.lean, root, skeleton + "\nset_option maxHeartbeats 0\n" +
                           f"#zr_build_index {json.dumps(str(index_path), ensure_ascii=False)}\n",
                           False, seconds=180)
        if build["state"] != "elaborated":
            raise RuntimeError(f"index build failed: {build}")
    if not (index_path / "stamp").is_file():
        raise RuntimeError("no completed index at the supplied path")
    os.environ["ZETA_PREMISE_INDEX"] = str(index_path)
    stamp = (index_path / "stamp").read_text()
    print("Index reused" if a.reuse_index else "Index built", stamp, round(time.monotonic() - start, 2), "s", flush=True)
    if a.checkpoints:
        a.checkpoints.mkdir(parents=True, exist_ok=False)

    def score(x):
        row = prior.with_tactics(rows[x["case"]])
        row["prelude"] += "\n" + ranker
        arms = list(methods)
        shift = int(x["sha256"][:2], 16) % len(arms)
        out = {}
        for arm in arms[shift:] + arms[:shift]:
            script = base.render(row, methods[arm])
            start = time.monotonic()
            v = base.check(a.lean, root, script, True, include_messages=True)
            v["elapsed_s"] = round(time.monotonic() - start, 3)
            if v["state"] == "proved":
                v["certificate"] = script
            v["retrieval"] = index.parse_rank(v.get("messages", []))
            v["search"] = diagnostic(v)
            out[arm] = v
        result = {**x, "arms": out}
        if a.checkpoints:
            path = a.checkpoints / (x["case"] + ".json")
            temp = path.with_suffix(".tmp")
            base.dump(temp, result)
            temp.replace(path)
        print(x["case"], {k: v["state"] for k, v in out.items()}, flush=True)
        return result

    with ThreadPoolExecutor(a.workers) as pool:
        pending = [pool.submit(score, x) for x in manifest["goals"]]
        by_case = {}
        for f in as_completed(pending):
            r = f.result()
            by_case[r["case"]] = r
    base.dump(a.out, {
        "frozen_sha256": base.digest(a.frozen.read_bytes()), "index_stamp": stamp,
        "budget": {"heartbeats": base.HEARTBEATS, "seconds": base.SECONDS, **({"soft_lookup_heartbeats": 55000, "tactic_reserve_heartbeats": 20000}
                     if a.residual else {"max_root_probe_heartbeats": 4000})},
        "trials": [by_case[x["case"]] for x in manifest["goals"]],
    })


if __name__ == "__main__":
    main()
