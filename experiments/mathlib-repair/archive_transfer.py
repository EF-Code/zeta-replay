"""Compare two goal-conditioned premise readers in the same imported scope."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from mine import FILES, REV, digest, run, select
from structural_choices import RESIDUAL
from typed_choices import inspect, write

# Fixed before any rank or theorem outcome was evaluated.
MODULES = ("Density", "Interval", "Piecewise", "Sigma", "Sum")
ARMS = ("direct", "lexical", "typed")
TAG = "zr-archive-json "
NAME = re.compile(r"Finset(?:\.[\w'!?]+)+")
MODES = ("apply {}", "rw [{}]", "rw [← {}]")


def portfolio(names):
    options = [RESIDUAL + "\ndone"]
    options += [pattern.format(n) + "\n" + RESIDUAL + "\ndone"
                for n in names for pattern in MODES]
    return "first\n" + "\n".join(
        "  | " + option.replace("\n", "\n    ") for option in options
    ) + "\n  | skip"


def run_family(args, module):
    path = f"Mathlib/Data/Finset/{module}.lean"
    raw = (args.mathlib / path).read_bytes()
    if raw != subprocess.check_output(["git", "-C", str(args.mathlib), "show", f"{REV}:{path}"]):
        raise ValueError(f"dirty source: {path}")
    src = raw.decode()
    rows = select(src, path, 5)
    if not rows:
        raise ValueError(f"empty cohort: {path}")
    reference = run(args.lean, src, rows, {r["id"]: r["chosen"] for r in rows}, "source")
    pos = src.index("\nmodule\n") + len("\nmodule\n")
    src = src[:pos] + "\nmeta import ArchiveRanks\n" + src[pos:]
    rows = [r | {"anchor": r["anchor"] + 2} for r in rows]
    ranking = inspect(args.lean, src, [(r, "zr_archive_rank_thminfo" if args.thminfo_only else "zr_archive_rank") for r in rows], details=True)
    data = []
    for r, receipt in zip(rows, ranking, strict=True):
        expected = reference[r["id"]]["state"]
        if receipt["state"] != expected:
            raise ValueError(f"rank probe drift: {r['id']}")
        items = [v[len(TAG):] for v in receipt["infos"] if v.startswith(TAG)]
        if len(items) != 1:
            raise ValueError(("unavailable rank receipt", r["id"], receipt))
        rank = json.loads(items[0])
        for arm in ARMS[1:]:
            names = rank[arm]
            if len(names) != min(6, rank["pool"]) or len(set(names)) != len(names) or not all(NAME.fullmatch(n) for n in names):
                raise ValueError((r["id"], arm, names))
        # The initial branch is identical; on failure the portfolio may try
        # apply and both rewrite orientations, in each reader's fixed order.
        tactics = [(r, portfolio(rank.get(arm, []))) for arm in ARMS]
        attempts = inspect(args.lean, src, tactics, audit=True, details=True)
        if any(s["state"] != expected for s in attempts):
            raise ValueError(f"solver drift: {r['id']}")
        options = [fmt.format(n) for n in dict.fromkeys(rank["lexical"] + rank["typed"])
                   for fmt in MODES]
        individual = inspect(args.lean, src, [(r, t) for t in options], audit=True)
        if any(s["state"] != expected for s in individual):
            raise ValueError(f"individual probe drift: {r['id']}")
        progress = {t: ob["label"] for t, ob in zip(options, individual, strict=True)}
        data.append(dict(id=r["id"], scope=path, line=r["line"], ranking=rank,
                         individual=progress,
                         outcomes=dict(zip(ARMS, attempts, strict=True))))
    return path, digest(raw), data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", type=Path, required=True)
    p.add_argument("--lean", required=True)
    p.add_argument("--thminfo-only", action="store_true")
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    if subprocess.check_output(["git", "-C", str(args.mathlib), "rev-parse", "HEAD"], text=True).strip() != REV:
        raise ValueError("unpinned Mathlib revision")
    paths = [f"Mathlib/Data/Finset/{m}.lean" for m in MODULES]
    FILES.update(dict.fromkeys(paths, "bounded_archive_transfer"))
    lean_path = os.environ.get("LEAN_PATH", "")
    data, sources = [], {}
    with TemporaryDirectory(prefix="zr-archive-") as d:
        file = Path(d) / "ArchiveRanks.lean"
        file.write_bytes(Path(__file__).with_name(file.name).read_bytes())
        subprocess.run([args.lean, "-o", "ArchiveRanks.olean", file.name], cwd=d, check=True)
        os.environ["LEAN_PATH"] = d + os.pathsep + lean_path
        try:
            with ThreadPoolExecutor(2) as ex:
                for path, sha, rows in ex.map(lambda m: run_family(args, m), MODULES):
                    sources[path] = sha
                    data.extend(rows)
        finally:
            os.environ["LEAN_PATH"] = lean_path
    summary = dict(goals=len(data), source_sha256=sources, mathlib_rev=REV,
                   thminfo_only=args.thminfo_only,
                   archive_sizes={r["id"]: r["ranking"]["pool"] for r in data})
    for arm in ARMS:
        summary[arm] = dict(
            labels=Counter(r["outcomes"][arm]["label"] for r in data),
            closed=[r["id"] for r in data if r["outcomes"][arm]["label"] == "closed"],
        )
    for arm in ARMS[1:]:
        labels = Counter()
        progressed_goals = 0
        for row in data:
            current = [row["individual"][fmt.format(n)] for n in row["ranking"][arm]
                       for fmt in MODES]
            labels.update(current)
            progressed_goals += any(v in {"progressed", "closed"} for v in current)
        summary[arm]["single_attempts"] = labels
        summary[arm]["goals_with_candidate_progress"] = progressed_goals
    args.out.mkdir(parents=True, exist_ok=True)
    write(args.out / "archive-transfer.json", data)
    write(args.out / "archive-transfer-summary.json", summary)
    print(summary, flush=True)


if __name__ == "__main__":
    main()
