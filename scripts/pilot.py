"""Export a pinned, training-only trace from the RH formalization."""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))
from scripts.build_dataset import build, digest
from scripts.train_colab import SOURCE_REPO, SOURCE_REV

MODULE = "New.Determinant.AuxiliaryForms.GridPaths"
EXTERNAL = {"Mathlib", "TauCeti", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq",
            "LeanSearchClient", "ProofWidgets", "ImportGraph", "Plausible"}


def collect_inputs(upstream: Path) -> dict:
    def read(*args):
        return subprocess.check_output(args, cwd=upstream, text=True).strip()

    if read("git", "rev-parse", "HEAD") != SOURCE_REV:
        raise ValueError("wrong upstream revision")
    if read("git", "status", "--porcelain", "--untracked-files=all", "--", "src", "lakefile.toml",
            "lake-manifest.json", "lean-toolchain", "ATTRIBUTION.md"):
        raise ValueError("upstream inputs are not clean")
    if "version 4.37.0-rc1," not in read("lake", "env", "lean", "--version"):
        raise ValueError("upstream pilot requires Lean 4.37.0-rc1")
    modules = {}
    queue = [MODULE]
    while queue:
        mod = queue.pop()
        if mod in modules:
            continue
        path = f"src/{mod.replace('.', '/')}.lean"
        source = upstream / path
        if source.is_file():
            raw = read("lake", "env", "lean", "--run", str(PROJECT / "lean/Imports.lean"), path)
            result = json.loads(raw.splitlines()[-1])
            if result["path"] != path:
                raise ValueError("import report did not match source path")
            imports = result["imports"]
            modules[mod] = {"split": "train" if mod == MODULE else "context", "file": path,
                            "sha256": digest(source.read_bytes()), "imports": imports}
            queue.extend(imports)
        elif mod.split(".")[0] in EXTERNAL:
            modules[mod] = {"split": "context", "imports": [], "external_boundary": True}
        else:
            raise ValueError(f"unresolved import: {mod}")
    return {"source_repository": SOURCE_REPO, "source_commit": SOURCE_REV, "modules": modules}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("upstream", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    upstream, output = args.upstream.resolve(), args.output.resolve()
    manifest = collect_inputs(upstream)
    output.mkdir(parents=True, exist_ok=False)
    path = manifest["modules"][MODULE]["file"]
    trace = output / f"{MODULE}.jsonl"
    subprocess.run(["lake", "env", "lean", "--tstack=400000", "--run",
                    str(PROJECT / "lean/Extract.lean"), path, MODULE, str(trace), "--upstream"],
                   cwd=upstream, check=True)
    cited = set()
    for line in (upstream / "ATTRIBUTION.md").read_text().splitlines():
        if line.lstrip().startswith(f"`{path}`"):
            cited.add(line.split("|")[1].strip().strip("`"))
    raw = trace.read_text().splitlines()
    def eligible(line):
        name = json.loads(line)["declaration"]
        return not any(name == x or name.endswith("." + x) for x in cited)
    clean = [line for line in raw if eligible(line)]
    trace.write_text("".join(line + "\n" for line in clean))
    rows = build(manifest, upstream, output)
    if not rows:
        raise ValueError("no usable rows")
    data = "".join(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n" for row in rows)
    (output / "manifest.json").write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    (output / "train.jsonl").write_text(data, encoding="utf-8")
    summary = {"module": MODULE, "source_commit": SOURCE_REV, "raw_rows": len(raw),
               "attributed_rows_excluded": len(raw) - len(clean), "curated_rows": len(rows),
               "declarations": len({r["declaration"] for r in rows}), "sha256": digest(data.encode()),
               "scope": "Source-elaborated training pilot; no independent replay or evaluation claim."}
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
