#!/usr/bin/env python3
"""Convert Lean elaboration traces to deterministic, provenance-rich JSONL."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import defaultdict
from pathlib import Path

SPLITS = ("train", "validation", "test")


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def audit_dependencies(modules: dict[str, dict]) -> None:
    """The manifest must list direct imports recursively for all project modules."""
    ranks = {split: rank for rank, split in enumerate(SPLITS)}
    for name, info in modules.items():
        if info["split"] not in ranks and info["split"] != "context":
            raise ValueError(f"unknown split for {name}")
        if not isinstance(info["imports"], list):
            raise ValueError(f"missing import inventory: {name}")
        rank = ranks.get(info["split"], -1)
        stack = list(info["imports"])
        seen = set()
        while stack:
            dep = stack.pop()
            if dep in seen:
                continue
            seen.add(dep)
            # External dependencies are listed explicitly with 'context'.
            if dep not in modules:
                raise ValueError(f"incomplete import inventory: {name} -> {dep}")
            other = modules[dep]
            if ranks.get(other["split"], -1) > rank:
                raise ValueError(f"split leakage: {name} imports {dep}")
            stack.extend(other["imports"])


def sanitize(rows: list[dict], source: bytes) -> list[dict]:
    buckets = defaultdict(dict)
    for row in rows:
        start, end = row["start_byte"], row["end_byte"]
        if not (type(start) is int and type(end) is int and 0 <= start < end <= len(source)):
            raise ValueError("invalid source interval")
        if source[start:end].decode("utf-8").strip() != row["tactic"]:
            raise ValueError("tactic does not match pinned source bytes")
        buckets[row["declaration"], start, end][json.dumps(row, sort_keys=True)] = row
    kept = []
    # Keep a progressed compound tactic atomically, not speculative attempts
    # or fallback tactics visited inside it by the elaborator.
    covered = defaultdict(lambda: -1)
    for (decl, start, end), bucket in sorted(buckets.items(), key=lambda x: (x[0][0], x[0][1], -x[0][2])):
        if len(bucket) != 1:
            covered[decl] = max(covered[decl], end)
            continue  # a reused span with incompatible contexts is ambiguous
        row = next(iter(bucket.values()))
        if start < covered[decl] or not row["goal_before"].strip():
            continue
        if row["goal_before"].strip() == row["goal_after"].strip():
            covered[decl] = max(covered[decl], end)
            continue
        kept.append(row)
        covered[decl] = end
    return kept


def build(manifest: dict, root: Path, trace_dir: Path) -> list[dict]:
    modules = manifest["modules"]
    audit_dependencies(modules)
    commit = manifest["source_commit"]
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("expected a full pinned Git commit")
    results = []
    fingerprints = {}
    for mod, info in sorted(modules.items()):
        split = info["split"]
        if split == "context":
            continue
        if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", mod):
            raise ValueError(f"unsafe module name: {mod}")
        path = (root / info["file"]).resolve()
        if not path.is_relative_to(root.resolve()):
            raise ValueError("source path escapes checkout")
        data = path.read_bytes()
        if digest(data) != info["sha256"]:
            raise ValueError(f"source hash mismatch: {mod}")
        traces = trace_dir / f"{mod}.jsonl"
        for row in sanitize([json.loads(line) for line in traces.read_text().splitlines()], data):
            key = digest(json.dumps([row["goal_before"].strip(), row["tactic"]], ensure_ascii=False).encode())
            if key in fingerprints:
                if fingerprints[key] != split:
                    raise ValueError(f"duplicate goal/tactic across splits: {mod}")
                continue
            fingerprints[key] = split
            results.append({**row, "module": mod, "split": split, "example_key": key,
                            "source": {"repository": manifest["source_repository"], "commit": commit,
                                       "file": info["file"], "sha256": info["sha256"]}})
    return results


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("manifest", type=Path)
    p.add_argument("source_root", type=Path)
    p.add_argument("trace_dir", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    rows = build(json.loads(args.manifest.read_text()), args.source_root, args.trace_dir)
    if not rows:
        p.error("no usable goal transitions")
    args.output.write_text(
        "".join(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n" for r in rows),
        encoding="utf-8",
    )


if __name__ == "__main__":
    main()
