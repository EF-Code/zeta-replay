"""Summarize paired textbook width outcomes without treating timeouts as proofs."""
from __future__ import annotations

from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

from discovery.textbook_width import WIDTHS


def summarize(manifest, result):
    expected = {g["case"] for g in manifest["goals"]}
    cases = result["cases"]
    if set(cases) != expected:
        raise ValueError("results do not cover the complete frozen cohort")
    keys = [str(w) for w in WIDTHS]
    if any(set(c["arms"]) != set(keys) for c in cases.values()):
        raise ValueError("missing width arm")
    counts = {w: dict(Counter(v["arms"][w]["state"] for v in cases.values())) for w in keys}
    pairs = {}
    for lo, hi in combinations(keys, 2):
        gained, lost, uses_hint = [], [], []
        for key, val in sorted(cases.items()):
            a, b = (val["arms"][w] for w in (lo, hi))
            if b["state"] == "proved" and a["state"] != "proved":
                gained.append(key)
                if b.get("proof_used_hint"):
                    uses_hint.append(key)
            if a["state"] == "proved" and b["state"] != "proved":
                lost.append(key)
        pairs[f"{lo}->{hi}"] = dict(gained=gained, lost=lost, proof_used_hint_on_gain=uses_hint)
    return dict(n=len(expected), counts=counts, pairs=pairs)


if __name__ == "__main__":
    from discovery.textbook_transfer import digest

    manifest, results = map(Path, sys.argv[1:])
    result = json.loads(results.read_text())
    if result["manifest_sha256"] != digest(manifest.read_bytes()):
        raise ValueError("manifest digest mismatch")
    print(json.dumps(summarize(json.loads(manifest.read_text()), result), indent=2))
