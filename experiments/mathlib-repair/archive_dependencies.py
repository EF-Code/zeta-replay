"""Audit proof-term dependency coverage without changing either archive reader."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from archive_transfer import MODES, MODULES, portfolio
from mine import FILES, REV, digest, instrument, select
from typed_choices import inspect, write

DATA = Path(__file__).resolve().parent / "data" / "typed-choices"
TAG = "zr-deps-json "
NAME = re.compile(r"[\w'!?]+(?:\.[\w'!?]+)*")


def compile_dependencies(lean, source, rows):
    code, _ = instrument(source, rows, {r["id"]: r["chosen"] for r in rows}, True)
    code = re.sub(r"(?m)^#print axioms (zrProbe\d+)$", r"\g<0>\n#zr_direct_deps \1", code)
    with TemporaryDirectory(prefix="zr-deps-src-") as d:
        file = Path(d) / "Replay.lean"
        file.write_text(code)
        p = subprocess.run([lean, "--json", str(file)], text=True, capture_output=True,
                           timeout=150, check=True)
    found = {}
    for line in p.stdout.splitlines():
        msg = json.loads(line)["data"]
        if msg.startswith(TAG):
            probe, deps = msg[len(TAG):].split(" ", 1)
            k = int(probe.removeprefix("zrProbe"))
            if k in found:
                raise ValueError(("duplicate dependency receipt", probe))
            found[k] = json.loads(deps)
    return [found[k] for k in range(len(rows))]


def family(args, archive, module):
    path = f"Mathlib/Data/Finset/{module}.lean"
    raw = (args.mathlib / path).read_bytes()
    if digest(raw) != args.pinned["source_sha256"][path]:
        raise ValueError(("source drift", path))
    src = raw.decode()
    rows = select(src, path, 5)
    i = src.index("\nmodule\n") + len("\nmodule\n")
    src = src[:i] + "\nmeta import ArchiveDeps\n" + src[i:]
    rows = [r | {"anchor": r["anchor"] + 2} for r in rows]
    deps = compile_dependencies(args.lean, src, rows)
    references = inspect(args.lean, src, [(r, r["chosen"]) for r in rows], audit=True)
    data = []
    for r, refs, control in zip(rows, deps, references, strict=True):
        old = archive[r["id"]]
        state = old["outcomes"]["typed"]["state"]
        if control["label"] != "closed" or control["state"] != state:
            raise ValueError(("reference failed or state drifted", r["id"], control))
        ranking = old["ranking"]
        pools = {arm: [d["name"] for d in refs if d["category"] == "pool"
                       and d["name"] in ranking[arm]] for arm in ("lexical", "typed")}
        by_cat = {c: [d["name"] for d in refs if d["category"] == c
                      and NAME.fullmatch(d["name"])]
                  for c in ("pool", "current_module", "outside_namespace")}
        oracle = {
            "same_scope": by_cat["pool"][:6],
            "wider_scope": (by_cat["pool"] + by_cat["current_module"] +
                            by_cat["outside_namespace"])[:6],
        }
        out = {}
        for arm, names in oracle.items():
            if not names:
                out[arm] = None
                continue
            # Keep the same six candidate slots; fill remaining slots with the
            # unchanged typed shortlist in its original order.
            menu = list(dict.fromkeys(names + ranking["typed"]))[:6]
            probes = [fmt.format(n) for n in names for fmt in MODES]
            result, *individual = inspect(args.lean, src, [(r, portfolio(menu))] +
                                          [(r, t) for t in probes], audit=True)
            if any(q["state"] != state for q in [result, *individual]):
                raise ValueError(("oracle state drift", r["id"]))
            out[arm] = dict(references=names, menu=menu, outcome=result,
                            single_moves=dict(zip(probes, individual, strict=True)))
        data.append(dict(id=r["id"], scope=path, line=r["line"], dependencies=refs,
                         overlap=pools, control=control, oracle=out))
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", type=Path, required=True)
    p.add_argument("--lean", required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    if subprocess.check_output(["git", "-C", str(args.mathlib), "rev-parse", "HEAD"],
                               text=True).strip() != REV:
        raise ValueError("unpinned Mathlib checkout")
    args.pinned = json.loads((DATA / "archive-transfer-public-summary.json").read_text())
    with gzip.open(DATA / "archive-transfer-public.json.gz", "rt") as f:
        archive = {r["id"]: r for r in json.load(f)}
    paths = [f"Mathlib/Data/Finset/{m}.lean" for m in MODULES]
    FILES.update(dict.fromkeys(paths, "bounded_archive_transfer"))
    path = os.environ.get("LEAN_PATH", "")
    with TemporaryDirectory(prefix="zr-deps-") as d:
        probe = Path(d) / "ArchiveDeps.lean"
        probe.write_bytes(Path(__file__).with_name(probe.name).read_bytes())
        subprocess.run([args.lean, "-o", "ArchiveDeps.olean", probe.name], cwd=d, check=True)
        os.environ["LEAN_PATH"] = d + os.pathsep + path
        try:
            with ThreadPoolExecutor(2) as ex:
                data = [row for family_data in ex.map(lambda m: family(args, archive, m), MODULES)
                        for row in family_data]
        finally:
            os.environ["LEAN_PATH"] = path
    if set(archive) != {r["id"] for r in data} or len(archive) != len(data):
        raise ValueError("cohort does not match the archived benchmark")
    summary = dict(goals=len(data), mathlib_rev=REV, source_sha256=args.pinned["source_sha256"],
                   reference_declarations=Counter(d["category"] for r in data for d in r["dependencies"]),
                   goals_with_pool_refs=sum(any(d["category"] == "pool" for d in r["dependencies"])
                                           for r in data),
                   shortlist_overlaps={a: sum(len(r["overlap"][a]) for r in data)
                                       for a in ("lexical", "typed")})
    for arm in ("same_scope", "wider_scope"):
        cases = [r["oracle"][arm] for r in data if r["oracle"][arm] is not None]
        summary[arm] = dict(tried=len(cases), labels=Counter(q["outcome"]["label"] for q in cases),
                            goals_with_reference_progress=sum(
                                any(v["label"] in ("progressed", "closed")
                                    for v in q["single_moves"].values()) for q in cases))
    args.out.mkdir(parents=True, exist_ok=True)
    write(args.out / "archive-dependencies.json", data)
    write(args.out / "archive-dependencies-summary.json", summary)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
