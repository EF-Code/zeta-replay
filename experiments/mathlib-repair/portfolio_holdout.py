"""Frozen two-route holdout: source-scoped goals and separate algebraic controls."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from archive_transfer import portfolio
from mine import FILES, REV, digest, select
from residual_portfolio import choices
from residual_retrieval import EXT, typed_rank
from typed_choices import inspect, write

# Fixed before any of these goals were passed to Lean.
MODULES = ("Max", "Sups", "Lattice/Fold", "Preimage", "SymmDiff", "SDiff")
CAP = 8
MIN_NATURAL = 8
ARMS = ("direct", "ext", "portfolio")
CONTROLS = (
    ("union_inter", "(s ∪ t) ∩ u", "(s ∩ u) ∪ (t ∩ u)"),
    ("inter_union", "(s ∩ t) ∪ u", "(s ∪ u) ∩ (t ∪ u)"),
    ("union_sdiff", "(s ∪ t) \\ u", "(s \\ u) ∪ (t \\ u)"),
    ("sdiff_union", "s \\ (t ∪ u)", "(s \\ t) ∩ (s \\ u)"),
    ("sdiff_inter", "s \\ (t ∩ u)", "(s \\ t) ∪ (s \\ u)"),
    ("inter_sdiff", "(s ∩ t) \\ u", "(s \\ u) ∩ (t \\ u)"),
    ("nested_sdiff", "(s \\ t) \\ u", "s \\ (t ∪ u)"),
    ("sdiff_cancel", "s \\ (s \\ t)", "s ∩ t"),
    ("filter_union", "(s ∪ t).filter p", "s.filter p ∪ t.filter p"),
    ("filter_sdiff", "(s \\ t).filter p", "s.filter p \\ t.filter p"),
    ("filter_comm", "(s.filter p).filter q", "(s.filter q).filter p"),
    ("filter_partition", "s.filter p ∪ s.filter (fun x => ¬ p x)", "s"),
)


def controls():
    text = ("module\nimport Mathlib.Data.Finset.SDiff\n"
            "import Mathlib.Data.Finset.Filter\n\n"
            "namespace ZetaPortfolioHoldout\n")
    body = ("apply Finset.ext\nintro x\n"
            "simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter] <;> tauto")
    rows = []
    for key, left, right in CONTROLS:
        signature = (" {α : Type} [DecidableEq α] (s t u : Finset α) "
                     "(p q : α → Prop) [DecidablePred p] [DecidablePred q]"
                     f" : {left} = {right}")
        anchor = len(text.splitlines())
        rows.append(dict(id=f"composition::{key}", anchor=anchor,
                         binder_target=signature, chosen=body, line=anchor + 1))
        text += f"theorem {key}{signature} := by\n  " + body.replace("\n", "\n  ") + "\n\n"
    return text + "end ZetaPortfolioHoldout\n", rows


def run(lean, source, rows):
    pos = source.index("module\n") + len("module\n")
    source = source[:pos] + "\nmeta import ArchiveRanks\n" + source[pos:]
    rows = [r | {"anchor": r["anchor"] + 2} for r in rows]
    if not rows:
        inspect(lean, source, [], audit=True)  # ensure pinned file itself elaborates
        return {}, []
    gate = inspect(lean, source, [(r, EXT) for r in rows], audit=True)
    selected = [(r, q) for r, q in zip(rows, gate, strict=True) if q["label"] == "progressed"]
    ref = inspect(lean, source, [(r, r["chosen"]) for r, _ in selected], audit=True)
    data = []
    for (row, g), positive in zip(selected, ref, strict=True):
        if positive["label"] != "closed" or positive["state"] != g["state"]:
            raise ValueError(("failed reference or state drift", row["id"]))
        rank, = inspect(lean, source, [(row, "zr_archive_rank")], details=True)
        if rank["state"] != g["state"]:
            raise ValueError(("rank state drift", row["id"]))
        shortlist = typed_rank(rank)["typed"]
        direct = portfolio(shortlist)
        ext = EXT + "\n" + direct
        plans = (direct, ext, choices(direct, ext))
        outcomes = inspect(lean, source, [(row, p) for p in plans], audit=True, details=True)
        if any(q["state"] != g["state"] for q in outcomes):
            raise ValueError(("solver state drift", row["id"]))
        data.append(dict(id=row["id"], line=row["line"], names=shortlist,
                         after_ext=g["residual"], outcomes=dict(zip(ARMS, outcomes, strict=True))))
    return {r["id"]: q["label"] for r, q in zip(rows, gate, strict=True)}, data


def build_summary(cohort):
    solved = {a: {r["id"] for r in cohort["rows"] if r["outcomes"][a]["label"] == "closed"}
              for a in ARMS}
    return dict(screened=len(cohort["gate"]), eligible=len(cohort["rows"]),
                gate=Counter(cohort["gate"].values()), source_sha256=cohort["source_sha256"],
                accepted={a: len(solved[a]) for a in ARMS},
                direct_only=sorted(solved["direct"] - solved["ext"]),
                ext_only=sorted(solved["ext"] - solved["direct"]),
                combined_extra_vs_ext=sorted(solved["portfolio"] - solved["ext"]),
                combined_misses_vs_union=sorted(
                    (solved["direct"] | solved["ext"]) - solved["portfolio"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--out", type=Path, required=True)
    a = parser.parse_args()
    if subprocess.check_output(["git", "-C", str(a.mathlib), "rev-parse", "HEAD"],
                               text=True).strip() != REV:
        raise ValueError("unpinned Mathlib checkout")
    paths = [f"Mathlib/Data/Finset/{m}.lean" for m in MODULES]
    FILES.update(dict.fromkeys(paths, "portfolio_holdout"))
    cohorts = {}
    old_path = os.environ.get("LEAN_PATH", "")
    with TemporaryDirectory(prefix="zr-holdout-") as d:
        probe = Path(d) / "ArchiveRanks.lean"
        probe.write_bytes(Path(__file__).with_name(probe.name).read_bytes())
        subprocess.run([a.lean, "-o", "ArchiveRanks.olean", probe.name], cwd=d, check=True)
        os.environ["LEAN_PATH"] = d + os.pathsep + old_path
        try:
            def family(path):
                raw = (a.mathlib / path).read_bytes()
                if raw != subprocess.check_output(["git", "-C", str(a.mathlib), "show", f"{REV}:{path}"]):
                    raise ValueError(("source drift", path))
                source = raw.decode()
                return path, digest(raw), *run(a.lean, source, select(source, path, CAP))
            with ThreadPoolExecutor(2) as ex:
                result = list(ex.map(family, paths))
            cohorts["natural"] = dict(
                source_sha256={p: h for p, h, _, _ in result},
                gate={k: v for _, _, g, _ in result for k, v in g.items()},
                rows=[r for _, _, _, rows in result for r in rows])
            if len(cohorts["natural"]["rows"]) < MIN_NATURAL:
                source, rows = controls()
                gate, data = run(a.lean, source, rows)
                cohorts["composition"] = dict(source_sha256={"generated": digest(source.encode())},
                                              gate=gate, rows=data)
        finally:
            os.environ["LEAN_PATH"] = old_path
    summary = dict(mathlib_rev=REV, cohorts={k: build_summary(v) for k, v in cohorts.items()})
    a.out.mkdir(parents=True, exist_ok=True)
    write(a.out / "portfolio-holdout.json", cohorts)
    write(a.out / "portfolio-holdout-summary.json", summary)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
