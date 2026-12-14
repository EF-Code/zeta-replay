"""Compare two rankers with identical outputs on a named textbook subset."""
import argparse
import json
import os
from pathlib import Path

from discovery import textbook_premise_index as index
from discovery import textbook_state_search as search
from discovery import textbook_transfer as base
from discovery import textbook_width as width


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", required=True)
    p.add_argument("--proofnet", type=Path, required=True)
    p.add_argument("--index", type=Path, required=True)
    p.add_argument("--manifest", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--prove", action="store_true", help="compare matched width-six proof verdicts")
    p.add_argument("cases", nargs="+")
    a = p.parse_args()
    root = a.proofnet.resolve()
    os.environ["ZETA_PREMISE_INDEX"] = str(a.index.resolve())
    enabled = {row["case"] for row in json.loads(a.manifest.read_text())["goals"]}
    rows = {row["case"]: row for row in base.source(root, count=10_000)}
    tactic_source = (search.ROOT / "lean" / "PremiseRank.lean").read_text().split("\n", 1)[1]
    data = {}
    for key in a.cases:
        if key not in enabled or key in data:
            raise ValueError(f"invalid or duplicate case {key}")
        row = search.with_tactics(rows[key])
        row["prelude"] += "\n" + tactic_source
        # Alternate order; resource comparison is Lean heartbeats, not CPU time.
        order = [("reference", "zr_index_rank_six"), ("bounded", "zr_bounded_rank_six")]
        if a.prove:
            order = [("reference", "zr_width_search 6"), ("bounded", "zr_bounded_width_six")]
        if len(data) % 2:
            order.reverse()
        measurements = {}
        for label, tactic in order:
            script = base.render(row, tactic) if a.prove else base.render(
                row, f"{tactic}\ndone", heartbeats=0)
            verdict = base.check(a.lean, root, script, True,
                                 seconds=base.SECONDS if a.prove else 90, include_messages=True)
            measurements[label] = {**index.parse_rank(verdict.get("messages", [])),
                                   **({"verdict": verdict} if a.prove else {})}
            if not a.prove and measurements[label]["rank_raw_heartbeats"] is None:
                raise RuntimeError(f"{key}/{label}: missing ranking: {verdict}")
        lists = [v["ranked_names"] for v in measurements.values()]
        if all(lists) and lists[0] != lists[1]:
            raise RuntimeError(f"{key}: ranking mismatch: {measurements}")
        data[key] = measurements
        width.write_checkpoint(a.out, data)
        print(key, {k: v["rank_raw_heartbeats"] for k, v in measurements.items()}, flush=True)


if __name__ == "__main__":
    main()
