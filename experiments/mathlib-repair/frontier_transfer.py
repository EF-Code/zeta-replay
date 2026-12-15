"""Lean-kernel comparison of direct, native greedy, and bounded rewrite search."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile
from textwrap import indent

from head_gate_transfer import MODULES
from mine import FILES, REV, digest, run, select
from native_rewrite_transfer import CHAINS
from structural_choices import RESIDUAL
from typed_choices import inspect, write

FRESH = ("BooleanAlgebra",)
ARMS = {
    "direct": RESIDUAL,
    "greedy": CHAINS[3] + "\n" + RESIDUAL,
    "frontier": "zr_frontier =>\n" + indent(RESIDUAL, "  "),
}


def family(args, module):
    path = f"Mathlib/Data/Finset/{module}.lean"
    raw = (args.mathlib / path).read_bytes()
    if raw != subprocess.check_output(["git", "-C", str(args.mathlib), "show", f"{REV}:{path}"]):
        raise ValueError(f"dirty source: {path}")
    src = raw.decode()
    rows = select(src, path, 5)
    if not rows:
        raise ValueError(f"empty cohort: {path}")
    ref = run(args.lean, src, rows, {r["id"]: r["chosen"] for r in rows}, "source")
    pos = src.index("\nmodule\n") + len("\nmodule\n")
    src = src[:pos] + "\nmeta import RewriteFrontier\n" + src[pos:]
    cases = [(r | {"anchor": r["anchor"] + 2}, arm) for r in rows for arm in ARMS]
    data = []
    receipts = inspect(args.lean, src, [(r, ARMS[arm]) for r, arm in cases], audit=True, details=True)
    for (r, arm), receipt in zip(cases, receipts, strict=True):
        if receipt["state"] != ref[r["id"]]["state"]:
            raise ValueError(f"state drift: {r['id']}")
        info = [m.removeprefix("zr-frontier ") for m in receipt["infos"] if m.startswith("zr-frontier ")]
        stats = None
        if arm == "frontier" and receipt["label"] != "rejected":
            if len(info) != 1:
                raise ValueError((r["id"], receipt))
            stats = dict(zip(("expanded", "tried", "duplicates", "unexpanded_queue", "distinct"),
                             map(int, info[0].split()), strict=True))
            if (not 0 <= stats["expanded"] <= 3 or not 0 <= stats["tried"] <= 3 * stats["expanded"]
                    or stats["tried"] != stats["duplicates"] + stats["distinct"]):
                raise ValueError(stats)
        data.append(dict(id=r["id"], path=path, arm=arm, stats=stats) | receipt)
    return path, digest(raw), data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", type=Path, required=True)
    p.add_argument("--lean", required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--cohort", choices=("diagnostic", "fresh"), required=True)
    args = p.parse_args()
    if subprocess.check_output(["git", "-C", str(args.mathlib), "rev-parse", "HEAD"], text=True).strip() != REV:
        raise ValueError("unpinned Mathlib revision")
    modules = MODULES if args.cohort == "diagnostic" else FRESH
    FILES.update(dict.fromkeys([f"Mathlib/Data/Finset/{m}.lean" for m in modules], "rewrite_frontier"))
    rows, sources = [], {}
    lean_path = os.environ.get("LEAN_PATH", "")
    with tempfile.TemporaryDirectory(prefix="zr-frontier-") as d:
        path = Path(d)
        (path / "RewriteFrontier.lean").write_bytes(Path(__file__).with_name("RewriteFrontier.lean").read_bytes())
        subprocess.run([args.lean, "-o", "RewriteFrontier.olean", "RewriteFrontier.lean"], cwd=d, check=True)
        os.environ["LEAN_PATH"] = d + os.pathsep + lean_path
        try:
            with ThreadPoolExecutor(2) as pool:
                for name, sha, receipts in pool.map(lambda m: family(args, m), modules):
                    sources[name] = sha
                    rows.extend(receipts)
        finally:
            os.environ["LEAN_PATH"] = lean_path
    metrics = Counter()
    for r in rows:
        metrics.update(r["stats"] or {})
    summary = dict(goals=len(rows)//len(ARMS), mathlib_rev=REV, files=sources, frontier_totals=dict(metrics))
    for arm in ARMS:
        trials = [r for r in rows if r["arm"] == arm]
        summary[arm] = dict(counts=dict(Counter(r["label"] for r in trials)),
                            closed_ids=[r["id"] for r in trials if r["label"] == "closed"])
    args.out.mkdir(parents=True, exist_ok=True)
    key = args.out / f"rewrite-frontier-{args.cohort}"
    write(key.with_suffix(".json"), rows)
    write(key.with_name(key.name + "-summary.json"), summary)
    print(summary, flush=True)


if __name__ == "__main__":
    main()
