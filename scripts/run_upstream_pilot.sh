#!/usr/bin/env bash
# Exact inputs are duplicated here only to bootstrap the Lake checkout.
set -euo pipefail
if [[ $# != 2 ]]; then echo "usage: $0 WORK_DIR OUTPUT_DIR" >&2; exit 2; fi
project=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
work=$(realpath -m -- "$1")
out=$(realpath -m -- "$2")
upstream="$work/upstream"
rev=d2b019fd1a88c07003e3c33d0c2e890bf5d7190e
repo=https://github.com/leanprover-community/riemann-hypothesis
mkdir -p "$upstream"
if [[ ! -d "$upstream/.git" ]]; then
  git -C "$upstream" init -q
  git -C "$upstream" remote add origin "$repo"
  git -C "$upstream" fetch --depth=1 -q origin "$rev"
  git -C "$upstream" checkout --detach -q FETCH_HEAD
fi
cd "$upstream"
[[ $(git rev-parse HEAD) == "$rev" ]]
lean --version | grep -F 'version 4.37.0-rc1,'
python - <<'PY'
import concurrent.futures
import json
import pathlib
import subprocess

root = pathlib.Path(".lake/packages")
root.mkdir(parents=True, exist_ok=True)

def prepare(pkg):
    name = pkg["name"].strip("«»")
    rev = pkg["rev"]
    folder = root / name
    folder.mkdir(exist_ok=True)
    def git(*args, **kwargs):
        return subprocess.run(["git", "-C", str(folder), *args], text=True, **kwargs)
    if not (folder / ".git").is_dir():
        git("init", "-q", check=True)
        git("remote", "add", "origin", pkg["url"], check=True)
    found = git("rev-parse", "--verify", "HEAD", capture_output=True)
    if found.returncode or found.stdout.strip() != rev:
        git("fetch", "-q", "--depth=1", "origin", rev, check=True)
        git("checkout", "-q", "--detach", "FETCH_HEAD", check=True)
    value = git("rev-parse", "HEAD", check=True, capture_output=True).stdout.strip()
    if value != rev:
        raise RuntimeError(f"revision mismatch for {name}")

with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    list(pool.map(prepare, json.loads(pathlib.Path("lake-manifest.json").read_text())["packages"]))
PY
# Extract only the Mathlib closure of the shared prelude, not the whole archive.
mapfile -t mathlib < <(awk '/^public import Mathlib[.]/ {print $3}' src/Lib/Speed.lean)
[[ ${#mathlib[@]} -gt 0 ]]
lake exe mathlib/cache get "${mathlib[@]}"
lake build +New.Determinant.AuxiliaryForms.GridPaths
python "$project/scripts/pilot.py" "$upstream" "$out"
mkdir "$out/upstream-notices"
cp -- LICENSE NOTICE ATTRIBUTION.md "$out/upstream-notices/"
