"""Test whether retrieving on the goal after Finset.ext improves proof closure."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from archive_transfer import NAME, TAG, portfolio
from mine import FILES, REV, digest, select
from typed_choices import inspect, write

MODULES = ("BooleanAlgebra", "Option", "PImage", "Prod", "Filter", "Union")
EXT = "apply Finset.ext\nintro zrElement"
ARMS = ("root_only", "ext_only", "ext_root", "ext_residual")


def typed_rank(receipt):
    records = [json.loads(line[len(TAG):]) for line in receipt["infos"] if line.startswith(TAG)]
    if len(records) != 1:
        raise ValueError(("missing rank receipt", receipt))
    ranking = records[0]
    names = ranking["typed"]
    if len(names) != min(6, ranking["pool"]) or len(set(names)) != len(names):
        raise ValueError(("invalid shortlist length", ranking))
    if not all(NAME.fullmatch(n) for n in names):
        raise ValueError(("invalid name", ranking))
    return ranking


def study_module(args, module):
    path = f"Mathlib/Data/Finset/{module}.lean"
    raw = (args.mathlib / path).read_bytes()
    if raw != subprocess.check_output(["git", "-C", str(args.mathlib), "show", f"{REV}:{path}"]):
        raise ValueError(("source drift", path))
    source = raw.decode()
    rows = select(source, path, 6)
    i = source.index("\nmodule\n") + len("\nmodule\n")
    source = source[:i] + "\nmeta import ArchiveRanks\n" + source[i:]
    rows = [r | {"anchor": r["anchor"] + 2} for r in rows]
    gate = inspect(args.lean, source, [(r, EXT) for r in rows], audit=True)
    eligible = [(r, g) for r, g in zip(rows, gate, strict=True) if g["label"] == "progressed"]
    refs = inspect(args.lean, source, [(r, r["chosen"]) for r, _ in eligible], audit=True)
    if any(r["label"] != "closed" for r in refs):
        raise ValueError(("failed reference control", path))
    data = []
    for r, g in eligible:
        root_probe, residual_probe = inspect(
            args.lean, source, [(r, "zr_archive_rank"), (r, EXT + "\nzr_archive_rank")],
            details=True)
        root, residual = map(typed_rank, (root_probe, residual_probe))
        if root_probe["state"] != g["state"] or residual_probe["residual"] != g["residual"]:
            raise ValueError(("probe state drift", r["id"]))
        if root["pool"] != residual["pool"]:
            raise ValueError(("archive scope drift", r["id"]))
        plans = [portfolio(root["typed"]), EXT + "\n" + portfolio([]),
                 EXT + "\n" + portfolio(root["typed"]), EXT + "\n" + portfolio(residual["typed"])]
        states = inspect(args.lean, source, [(r, p) for p in plans], audit=True, details=True)
        if any(q["state"] != g["state"] for q in states):
            raise ValueError(("outcome state drift", r["id"]))
        data.append(dict(id=r["id"], line=r["line"], root=root, residual=residual,
                         after_ext=g["residual"], outcomes=dict(zip(ARMS, states, strict=True))))
    return path, digest(raw), {r["id"]: g["label"] for r, g in zip(rows, gate, strict=True)}, data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if subprocess.check_output(["git", "-C", str(args.mathlib), "rev-parse", "HEAD"],
                               text=True).strip() != REV:
        raise ValueError("unpinned Mathlib checkout")
    FILES.update({f"Mathlib/Data/Finset/{m}.lean": "residual_transfer" for m in MODULES})
    path = os.environ.get("LEAN_PATH", "")
    with TemporaryDirectory(prefix="zr-residual-") as d:
        probe = Path(d) / "ArchiveRanks.lean"
        probe.write_bytes(Path(__file__).with_name(probe.name).read_bytes())
        subprocess.run([args.lean, "-o", "ArchiveRanks.olean", probe.name], cwd=d, check=True)
        os.environ["LEAN_PATH"] = d + os.pathsep + path
        try:
            with ThreadPoolExecutor(2) as ex:
                modules = list(ex.map(lambda m: study_module(args, m), MODULES))
        finally:
            os.environ["LEAN_PATH"] = path
    gates = {k: v for _, _, gate, _ in modules for k, v in gate.items()}
    rows = [r for _, _, _, data in modules for r in data]
    summary = dict(goals=len(rows), mathlib_rev=REV, gate=Counter(gates.values()),
                   source_sha256={p: sha for p, sha, _, _ in modules},
                   changed_shortlists=sum(r["root"]["typed"] != r["residual"]["typed"] for r in rows),
                   arms={a: [r["id"] for r in rows if r["outcomes"][a]["label"] == "closed"]
                         for a in ARMS})
    args.out.mkdir(parents=True, exist_ok=True)
    write(args.out / "residual-retrieval.json", {"gates": gates, "rows": rows})
    write(args.out / "residual-retrieval-summary.json", summary)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
