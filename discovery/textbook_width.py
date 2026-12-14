"""Run matched frozen ProofNet shortlist widths, with no-hint control."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import subprocess
from threading import Lock
import time

from discovery import textbook_premise_index as index
from discovery import textbook_shortlist as screen
from discovery import textbook_state_search as search
from discovery import textbook_transfer as base

SALT = "zr-external-width-v1"
WIDTHS = (0, 1, 3, 6)
QUOTAS = dict(Artin=2, Axler=1, Dummit=3, Herstein=3, Munkres=3, Rudin=3)
OLD = screen.LATE_OLD + ("textbook-residual-retrieval/frozen-strict.json",)
KEYS = ("case", "name", "family", "sha256")


def balanced_order(sha):
    offset = int(sha[:2], 16) % len(WIDTHS)
    return WIDTHS[offset:] + WIDTHS[:offset]


def freeze(rows, old, elaborate, *, salt=SALT, quotas=QUOTAS):
    refs = [rows[i] for i in sorted(old & rows.keys())]
    goals, checks, counts = [], [], Counter()
    for row in rows.values():
        family = row["family"]
        if row["case"] in old or counts[family] >= quotas[family]:
            continue
        key = row["case"]
        dup = next((r["case"] for r in refs if screen.overlapping(row, r)), None)
        if dup:
            checks.append(dict(case=key, duplicate_of=dup))
            continue
        state = elaborate(row)["state"]
        checks.append(dict(case=key, elaboration=state))
        # A broken toolchain or budget failure must not masquerade as ineligibility.
        if state in {"timeout", "budget"}:
            raise RuntimeError(f"{key}: statement screening hit {state}")
        if state == "elaborated":
            counts[family] += 1
            goals.append({k: row[k] for k in KEYS})
            refs.append(row)
    return dict(source_revision=base.REV, mathlib_revision=index.MATHLIB_REV, salt=salt,
                prior_case_count=len(old), goals=goals, screening=checks, quotas=quotas,
                shortfalls={f: n - counts[f] for f, n in quotas.items() if counts[f] < n})


def validate(manifest, rows, old, *, salt=SALT, quotas=QUOTAS):
    if (manifest["source_revision"], manifest["mathlib_revision"], manifest["salt"],
        manifest["prior_case_count"], manifest["quotas"]) != (
        base.REV, index.MATHLIB_REV, salt, len(old), quotas
    ):
        raise ValueError("manifest provenance drift")
    goals = manifest["goals"]
    counts = Counter(x["family"] for x in goals)
    if not goals or any(counts[f] > n for f, n in quotas.items()) or manifest["shortfalls"] != {
        f: n - counts[f] for f, n in quotas.items() if counts[f] < n
    }:
        raise ValueError("invalid cohort quotas")
    refs = [rows[i] for i in sorted(old & rows.keys())]
    for item in goals:
        row = rows[item["case"]]
        if (set(item) != set(KEYS) or any(item[k] != row[k] for k in KEYS)
            or row["case"] in old or any(screen.overlapping(row, r) for r in refs)):
            raise ValueError(f"cohort drift or overlap: {item['case']}")
        refs.append(row)


def write_checkpoint(path, data):
    """Replace only after a complete, flushed write; readers see a valid snapshot."""
    temp = path.with_name(path.name + ".partial")
    with temp.open("w") as stream:
        json.dump(data, stream, sort_keys=True, ensure_ascii=False, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    temp.replace(path)


def restore(path, metadata, goals):
    if not path.exists():
        return {}
    saved = json.loads(path.read_text())
    if {k: v for k, v in saved.items() if k != "cases"} != metadata:
        raise ValueError("checkpoint benchmark or environment mismatch")
    by_case = {g["case"]: balanced_order(g["sha256"]) for g in goals}
    for key, row in saved["cases"].items():
        order = by_case.get(key)
        if order is None or tuple(row["order"]) != order:
            raise ValueError(f"unexpected checkpoint case or order: {key}")
        arms = row["arms"]
        if not arms or set(arms) != {str(w) for w in order[:len(arms)]}:
            raise ValueError(f"invalid checkpoint arm prefix: {key}")
        if any(v["state"] not in {"proved", "budget", "timeout", "rejected", "audit_rejected"}
               for v in arms.values()):
            raise ValueError(f"invalid checkpoint verdict: {key}")
    return saved["cases"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True)
    p.add_argument("--proofnet", type=Path, required=True)
    p.add_argument("--index", type=Path, required=True)
    p.add_argument("--manifest", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--workers", type=int, default=3)
    a = p.parse_args()
    root = a.proofnet.resolve()
    rev = subprocess.check_output(["git", "-C", root / ".lake/packages/mathlib",
                                   "rev-parse", "HEAD"], text=True).strip()
    if rev != index.MATHLIB_REV:
        raise ValueError(f"Mathlib revision mismatch: {rev}")
    # Fail before screening when an import is missing or the prelude is broken.
    preflight = base.check(a.lean, root, base.IMPORTS + "\nexample : True := trivial\n", False)
    if preflight["state"] != "elaborated":
        raise RuntimeError(f"import preflight: {preflight}")
    rows, old = screen.source(root, salt=SALT, old_paths=OLD)
    body = (search.ROOT / "lean" / "PremiseRank.lean").read_text().split("\n", 1)[1]
    out_index = a.index.resolve()
    start = time.monotonic()
    build_source = search.with_tactics({"prelude": base.IMPORTS})["prelude"]
    index_input = build_source + "\n" + body + "\nset_option maxHeartbeats 0\n" + (
        f"#zr_build_index {json.dumps(str(out_index))}\n")

    def checked_index():
        build = base.check(a.lean, root, index_input, False, seconds=180)
        if build["state"] != "elaborated" or not (out_index / "stamp").is_file():
            raise RuntimeError(f"index build: {build}")
        print("index built", round(time.monotonic() - start, 2), "s", flush=True)

    def elaborate(row):
        return base.check(a.lean, root, base.render(row, None), False)

    with ThreadPoolExecutor(1) as builder:
        index_job = builder.submit(checked_index)
        if not a.manifest.exists():
            chosen = []
            for family, n in QUOTAS.items():
                fresh = [r for k, r in rows.items() if k not in old and r["family"] == family]
                chosen.extend(fresh[:n + 1])
            with ThreadPoolExecutor(min(3, a.workers)) as prefetch:
                checked = {r["case"]: prefetch.submit(elaborate, r) for r in chosen}
                manifest = freeze(rows, old, lambda r: checked[r["case"]].result()
                                  if r["case"] in checked else elaborate(r))
            validate(manifest, rows, old)
            write_checkpoint(a.manifest, manifest)
        else:
            manifest = json.loads(a.manifest.read_text())
            validate(manifest, rows, old)
        print("cohort", len(manifest["goals"]), "shortfalls", manifest["shortfalls"], flush=True)
        index_job.result()

    metadata = dict(manifest_sha256=base.digest(a.manifest.read_bytes()),
                    lean_version=subprocess.check_output([a.lean, "--version"], text=True).strip(),
                    heartbeats=base.HEARTBEATS, seconds=base.SECONDS, workers=a.workers,
                    engine_sha256=base.digest(
                        (search.with_tactics({"prelude": base.IMPORTS})["prelude"] + body).encode()),
                    harness_sha256=base.digest(b"".join(
                        Path(f).read_bytes() for f in (__file__, base.__file__, index.__file__,
                                                       screen.__file__, search.__file__))))
    results = restore(a.out, metadata, manifest["goals"])
    remaining = [g for g in manifest["goals"]
                 if len(results.get(g["case"], {}).get("arms", {})) < len(WIDTHS)]
    if not remaining:
        print("cohort already complete", flush=True)
        return
    os.environ["ZETA_PREMISE_INDEX"] = str(out_index)
    lock = Lock()

    def trial(item):
        row = search.with_tactics(rows[item["case"]])
        row["prelude"] += "\n" + body
        order = balanced_order(item["sha256"])
        key = item["case"]
        with lock:
            arms = dict(results.get(key, {}).get("arms", {}))
        for width in order:
            if str(width) in arms:
                continue
            t = time.monotonic()
            v = base.check(a.lean, root, base.render(row, f"zr_width_search {width}"),
                           True, include_messages=True)
            if v["state"] in {"rejected", "audit_rejected"} and not any(
                "zr-search expanded=" in msg for _, msg in v.get("messages", [])
            ):
                raise RuntimeError(f"{key}/{width}: proof harness did not complete: {v}")
            rank = index.parse_rank(v.get("messages", []))
            arms[str(width)] = {**v, **screen.diagnostic(v), **rank,
                                "wall_s": round(time.monotonic() - t, 3)}
            observed = [v["ranked_names"] for v in arms.values() if v["ranked_names"]]
            if observed and any(x != observed[0] for x in observed):
                raise RuntimeError(f"{key}: inconsistent shortlist across arms")
            with lock:
                results[key] = dict(order=order, arms=dict(arms))
                write_checkpoint(a.out, {**metadata, "cases": results})
                print(key, width, v["state"], flush=True)

    with ThreadPoolExecutor(a.workers) as pool:
        jobs = [pool.submit(trial, item) for item in remaining]
        for future in as_completed(jobs):
            future.result()


if __name__ == "__main__":
    main()
