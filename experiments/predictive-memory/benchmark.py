"""Synthetic memory-policy stress test with a frozen Lean solver."""
from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
import random
import re
import subprocess
from tempfile import TemporaryDirectory

import numpy as np

LANES, DIM, SLOTS, READS = 8, 6, 8, 5
PERM = (3, 6, 5, 0, 7, 2, 1, 4)
ARMS = ("recent", "similarity", "structural", "predictive", "shuffled", "blend", "full")
REGIMES = ("stable_cue", "changed_goal", "split_evidence")
FAMILIES = ("implication", "equality", "order")
TACTIC = "grind"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


@dataclass(frozen=True)
class Record:
    index: int
    lane: int
    x: int
    y: int


def train(seed, shuffle=False):
    """Predict the future target embedding from a prefix cue.

    Jointly fit context and target embedding tables with in-batch-equivalent
    all-lane negatives. No Lean goal, solver outcome, or test data is used.
    """
    rng = np.random.default_rng(seed)
    cue = rng.integers(0, LANES, 2048)
    target = np.asarray(PERM)[cue]
    noise = rng.random(len(cue)) < .15
    target[noise] = rng.integers(0, LANES, sum(noise))
    if shuffle:
        rng.shuffle(target)
    a = rng.normal(0, .12, (LANES, DIM))
    b = rng.normal(0, .12, (LANES, DIM))
    for _ in range(180):
        logits = a[cue] @ b.T
        probs = np.exp(logits - logits.max(axis=1, keepdims=True))
        probs /= probs.sum(axis=1, keepdims=True)
        probs[np.arange(len(cue)), target] -= 1
        probs /= len(cue)
        ga = np.zeros_like(a)
        np.add.at(ga, cue, probs @ b)
        gb = probs.T @ a[cue]
        a -= .8 * (ga + .002 * a)
        b -= .8 * (gb + .002 * b)
    return a @ b.T


def episode(seed, regime):
    rng = random.Random(seed)
    cue = rng.randrange(LANES)
    expected = PERM[cue]
    active = expected if regime != "changed_goal" else (expected + rng.randrange(1, LANES)) % LANES
    x, m, n, y, *noise = rng.sample(range(256), 60)
    bridge_lane = (active + 1) % LANES if regime == "split_evidence" else active
    stream = [(active, x, m), (bridge_lane, m, n), (active, n, y)]
    # A few tag-matched and endpoint-matched distractors. They cannot
    # complete a proof: every off-path destination is a fresh sink.
    for i in range(19):
        other = (active + rng.randrange(1, LANES)) % LANES
        tag = active if i in (1, 4, 11) else other
        a, b = noise[2 * i:2 * i + 2]
        if i % 5 == 0:
            a = x
        if i % 7 == 0:
            a, b = noise[2 * i], y
        stream.append((tag, a, b))
    head, tail = stream[:3], stream[3:]
    rng.shuffle(head)
    # Required edges are delayed, but not all at position zero.
    ordered = tail[:2] + head + tail[2:]
    records = [Record(i, *r) for i, r in enumerate(ordered)]
    return cue, (x, y), records, {(x, m), (m, n), (n, y)}


def similarity(record, query):
    # All propositions use the same syntax within one episode; endpoint
    # overlap is its bag-of-symbol similarity. The middle edge has none.
    return len({record.x, record.y} & set(query))


def reader_ranks(records, query):
    """Score the center of a possible three-edge bridge using only metadata."""
    x, y = query
    predecessor = {r.y for r in records if r.x == x}
    successor = {r.x for r in records if r.y == y}
    middle = {(r.x, r.y) for r in records if r.x in predecessor and r.y in successor}
    left = {a for a, _ in middle}
    right = {b for _, b in middle}
    return {r: (int((r.x, r.y) in middle or (r.x == x and r.y in left)
                   or (r.y == y and r.x in right)), similarity(r, query), r.index)
            for r in records}


def retain(records, cue, query, scores, arm, reader):
    if arm == "full":
        return records, records
    resident = []
    for row in records:
        candidates = resident + [row]
        structural = reader_ranks(candidates, query) if arm == "structural" else {}
        key = {
            "recent": lambda r: (r.index,),
            "structural": lambda r: structural[r],
            "similarity": lambda r: (similarity(r, query), r.index),
            "predictive": lambda r: (scores[0][cue, r.lane], r.index),
            "shuffled": lambda r: (scores[1][cue, r.lane], r.index),
            "blend": lambda r: (scores[0][cue, r.lane], r.index),
        }[arm]
        if arm == "blend":
            # Reserve two slots for most recent records; learn the rest.
            recent = sorted(candidates, key=lambda r: r.index, reverse=True)[:2]
            other = sorted((r for r in candidates if r not in recent), key=key, reverse=True)
            resident = recent + other[:SLOTS-2]
        else:
            resident = sorted(candidates, key=key, reverse=True)[:SLOTS]
        assert len(resident) <= SLOTS
    ranks = reader_ranks(resident, query) if reader == "structure" else {}
    retrieved = sorted(resident, key=lambda r: ranks.get(r, (0, similarity(r, query), r.index)), reverse=True)[:READS]
    return resident, retrieved


def format_trial(name, family, goal, records):
    x, y = goal
    nodes = sorted({x, y} | {n for r in records for n in (r.x, r.y)})
    op, typ = {"implication": ("→", "Prop"), "equality": ("=", "Int"),
               "order": ("≤", "Int")}[family]
    binder = " ".join(f"v{i}" for i in nodes)
    hyps = " ".join(f"(h{r.index} : v{r.x} {op} v{r.y})" for r in records)
    return f"theorem {name} ({binder} : {typ}) {hyps} : v{x} {op} v{y} := by {TACTIC}"


def lean_batch(lean, snippets):
    lines, where = ["import Lean", "set_option maxHeartbeats 50000"], {}
    for name, code in snippets:
        for line in (code, f"#print axioms {name}"):
            lines.append(line)
            where[len(lines)] = name
    with TemporaryDirectory() as folder:
        file = Path(folder) / "Eval.lean"
        file.write_text("\n".join(lines) + "\n")
        run = subprocess.run([lean, "--json", str(file)], text=True, capture_output=True, timeout=180)
    if run.stderr:
        raise RuntimeError(run.stderr)
    failures, audits = {}, {}
    for entry in map(json.loads, run.stdout.splitlines()):
        line, data = entry["pos"]["line"], entry["data"]
        name = where.get(line)
        if entry["severity"] == "error":
            if not name or not data.startswith(("`grind` failed", "unsolved goals")):
                raise RuntimeError(entry)
            failures[name] = data.splitlines()[0]
        if entry["severity"] == "information" and name and data.startswith(f"'{name}'"):
            found = re.search(r"depends on axioms: \[(.*)\]", data)
            if found and not set(found[1].split(", ")) <= ALLOWED:
                if name not in failures or "sorryAx" not in found[1].split(", "):
                    raise RuntimeError(entry)
            elif not found and "does not depend on any axioms" not in data:
                raise RuntimeError(entry)
            audits[name] = data
    if bool(run.returncode) != bool(failures):
        raise RuntimeError(run.returncode)
    return {name: (False, failures[name]) if name in failures else (True, audits[name])
            for name, _ in snippets}


def evaluate(lean, size, reader, variant=False):
    scores = (train(410), train(410, shuffle=True))
    if not all(np.isfinite(x).all() for x in scores):
        raise ValueError("nonfinite trained score")
    rows, snippets = [], []
    for ri, regime in enumerate(REGIMES):
        for i in range(size):
            seed = 11000 + 1000 * ri + i + 20000 * variant
            cue, goal, records, needed = episode(seed, regime)
            family = FAMILIES[i % len(FAMILIES)]
            for arm in ARMS:
                resident, fetched = retain(records, cue, goal, scores, arm, reader)
                hit = len(needed & {(r.x, r.y) for r in fetched})
                name = f"sgf_{ri}_{i}_{arm}"
                rows.append(dict(name=name, regime=regime, seed=seed, family=family,
                                 arm=arm, present_hits=len(needed & {(r.x, r.y) for r in resident}), retained=[r.index for r in resident],
                                 fetched=[r.index for r in fetched], bridge_hits=hit))
                snippets.append((name, format_trial(name, family, goal, fetched)))
    results = {}
    for i in range(0, len(snippets), 48):
        results.update(lean_batch(lean, snippets[i:i+48]))
    counts = {r: defaultdict(int) for r in REGIMES}
    intact = {r: defaultdict(int) for r in REGIMES}
    for row in rows:
        row["closed"], row["receipt"] = results[row["name"]]
        if row["arm"] == "full" and not row["closed"]:
            raise RuntimeError(("full-history positive control failed", row))
        if row["closed"] != (row["bridge_hits"] == 3):
            raise RuntimeError(("closure/bridge mismatch", row))
        counts[row["regime"]][row["arm"]] += row["closed"]
        intact[row["regime"]][row["arm"]] += row["present_hits"] == 3
    return {"goals_per_regime": size, "slots": SLOTS, "reads": READS,
            "heartbeat_cap": 50000, "tactic": TACTIC, "replicate": variant,
            "reader": reader, "closed": counts, "intact_in_resident": intact, "receipts": rows}


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--size", default=24, type=int)
    p.add_argument("--reader", choices=("endpoints", "structure"), required=True)
    p.add_argument("--replicate", action="store_true")
    p.add_argument("--out", required=True, type=Path)
    args = p.parse_args()
    if not 0 < args.size <= 240:
        p.error("size must be 1..240")
    report = evaluate(args.lean, args.size, args.reader, args.replicate)
    args.out.write_text(json.dumps(report, ensure_ascii=False, separators=(",", ":")) + "\n")
    print(json.dumps(report["closed"], sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
