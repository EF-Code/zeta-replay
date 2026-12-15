"""Equal-budget branch and rewrite-composition ablation on the residual pilot."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path
import subprocess

from archive_transfer import NAME, portfolio
from mine import FILES, REV, digest, select
from residual_retrieval import EXT
from structural_choices import RESIDUAL
from typed_choices import inspect, write

DATA = Path(__file__).resolve().parent / "data" / "typed-choices"


def choices(*plans):
    return "first\n" + "\n".join("  | " + p.replace("\n", "\n    ") + "\n    done"
                              for p in plans) + "\n  | skip"


def study(args, path, sha, prior):
    raw = (args.mathlib / path).read_bytes()
    if digest(raw) != sha:
        raise ValueError(("source drift", path))
    source = raw.decode()
    FILES[path] = "residual_transfer"
    sites = {r["id"]: r for r in select(source, path, 6)}
    cohort = []
    for old in prior:
        row = sites[old["id"]]
        names = old["root"]["typed"]
        if len(names) != 6 or len(set(names)) != 6 or not all(NAME.fullmatch(n) for n in names):
            raise ValueError(("invalid root shortlist", names))
        base = portfolio(names)
        ext = EXT + "\n" + base
        compose = EXT + "\nsimp only [" + ", ".join(names) + "]\n" + RESIDUAL
        plans = dict(root=base, ext=ext,
                     root_then_ext=choices(base, ext), ext_then_root=choices(ext, base),
                     root_then_ext_then_compose=choices(base, ext, compose))
        results = inspect(args.lean, source, [(row, p) for p in plans.values()], audit=True,
                          details=True)
        expected = old["outcomes"]["ext_root"]["state"]
        if any(r["state"] != expected for r in results):
            raise ValueError(("state drift", row["id"]))
        for arm, receipt in zip(("root_only", "ext_root"), results[:2], strict=True):
            if old["outcomes"][arm]["label"] != receipt["label"]:
                raise ValueError(("baseline drift", row["id"], arm))
        cohort.append(dict(id=row["id"], candidates=names,
                           outcomes=dict(zip(plans, results, strict=True))))
    return cohort


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", type=Path, required=True)
    p.add_argument("--lean", required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    if subprocess.check_output(["git", "-C", str(args.mathlib), "rev-parse", "HEAD"],
                               text=True).strip() != REV:
        raise ValueError("unpinned Mathlib checkout")
    meta = json.loads((DATA / "residual-retrieval-summary.json").read_text())
    with gzip.open(DATA / "residual-retrieval.json.gz", "rt") as f:
        previous = json.load(f)["rows"]
    def family(entry):
        path, sha = entry
        return study(args, path, sha, [r for r in previous if r["id"].startswith(path + "::")])
    with ThreadPoolExecutor(2) as ex:
        rows = [r for chunk in ex.map(family, meta["source_sha256"].items()) for r in chunk]
    if {r["id"] for r in rows} != {r["id"] for r in previous} or len(rows) != len(previous):
        raise ValueError("cohort drift")
    summary = dict(goals=len(rows), mathlib_rev=REV, source_sha256=meta["source_sha256"],
                   arms={a: [r["id"] for r in rows if r["outcomes"][a]["label"] == "closed"]
                         for a in rows[0]["outcomes"]})
    args.out.mkdir(parents=True, exist_ok=True)
    write(args.out / "residual-portfolio.json", rows)
    write(args.out / "residual-portfolio-summary.json", summary)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
