"""Return at most three exact records after a bounded archive index probe."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path

from benchmark import FAMILIES, REGIMES, episode, format_trial, lean_batch, train

DEFAULT_TOP = 2


def retrieve(records, cue, goal, scores, policy, top):
    # This offline index represents access to cold metadata, not resident RAM.
    outgoing, incoming, edges = defaultdict(list), defaultdict(list), {}
    for r in records:
        outgoing[r.x].append(r)
        incoming[r.y].append(r)
        edges[(r.x, r.y)] = r

    x, y = goal
    def shortlist(rows):
        if policy == "recent":
            return sorted(rows, key=lambda r: r.index, reverse=True)[:top]
        ranked = sorted(rows, key=lambda r: (scores[cue, r.lane], r.index), reverse=True)
        if policy == "predictive":
            return ranked[:top]
        # Seek distinct lane evidence instead of spending all slots on one lane.
        picks = []
        for row in ranked:
            if not any(r.lane == row.lane for r in picks):
                picks.append(row)
            if len(picks) == top:
                return picks
        return (picks + [r for r in ranked if r not in picks])[:top]

    left, right = shortlist(outgoing[x]), shortlist(incoming[y])
    probes = 0
    for a in left:
        for b in right:
            probes += 1
            if mid := edges.get((a.y, b.x)):
                return [a, mid, b], probes
    return [], probes


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--top", type=int, default=DEFAULT_TOP, choices=(2, 4, 6))
    p.add_argument("--out", required=True, type=Path)
    args = p.parse_args()
    scores = train(410)
    rows, snippets = [], []
    for ri, regime in enumerate(REGIMES):
        for i in range(24):
            seed = 51000 + 1000 * ri + i
            cue, goal, records, gold = episode(seed, regime)
            for policy in ("recent", "predictive", "diverse"):
                fetched, probes = retrieve(records, cue, goal, scores, policy, args.top)
                assert len(fetched) <= 3 and probes <= args.top ** 2
                if fetched and {(r.x, r.y) for r in fetched} != gold:
                    raise ValueError("generated an unexpected alternative path")
                name = f"archive_{ri}_{i}_{policy}"
                snippets.append((name, format_trial(name, FAMILIES[i % 3], goal, fetched)))
                rows.append(dict(name=name, seed=seed, regime=regime, policy=policy,
                                 fetched=[r.index for r in fetched], probes=probes))
    receipt = {}
    for i in range(0, len(snippets), 48):
        receipt.update(lean_batch(args.lean, snippets[i:i + 48]))
    counts = defaultdict(Counter)
    for row in rows:
        row["closed"], row["receipt"] = receipt[row["name"]]
        if row["closed"] != bool(row["fetched"]):
            raise RuntimeError(row)
        counts[row["regime"]][row["policy"]] += row["closed"]
    args.out.write_text(json.dumps({"top_per_endpoint": args.top, "max_exact_reads": 3, "closed": counts, "receipts": rows},
                                   separators=(",", ":")) + "\n")
    print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    main()
