#!/usr/bin/env bash
set -euo pipefail
# This script is intended for a disposable standard Ubuntu GitHub runner with
# Docker. It uses only public dependencies, never an inference key.
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
: "${RUNNER_TEMP:?Use an isolated runner scratch directory}"
work="$RUNNER_TEMP/zr-harbor-isolation"
[[ ! -e "$work" ]] || { echo 'Scratch already exists' >&2; exit 1; }
mkdir -p "$work"
lean="$work/lean"
mkdir "$lean"
curl -fsSL --retry 3 --max-time 600 -o "$work/lean.tar.zst" https://github.com/leanprover/lean4/releases/download/v4.37.0-rc1/lean-4.37.0-rc1-linux.tar.zst
echo "2e1bbb832870bb81b7131cb70b13aec2cc7ed9f22e2bdbb236b86076ae20382d  $work/lean.tar.zst" | sha256sum -c -
tar --zstd -xf "$work/lean.tar.zst" --strip-components=1 -C "$lean"
rm "$work/lean.tar.zst"
export PATH="$lean/bin:$PATH" MATHLIB_CACHE_DIR="$work/mathlib-cache" XDG_CACHE_HOME="$work/cache" LEAN_NUM_THREADS=2
mkdir -p "$MATHLIB_CACHE_DIR" "$XDG_CACHE_HOME"
bash scripts/run_upstream_pilot.sh "$work/source" "$work/trace-export"
upstream="$work/source/upstream"
git init -q "$work/repo2rlenv"
git -C "$work/repo2rlenv" remote add origin https://github.com/huggingface/Repo2RLEnv
git -C "$work/repo2rlenv" fetch --depth=1 origin 0c2118b5959aad1294fe693ea49cca63569bef33
git -C "$work/repo2rlenv" checkout --detach FETCH_HEAD
python -m venv "$work/venv"
"$work/venv/bin/pip" install --disable-pip-version-check 'harbor==0.28.0' 'tomli-w==1.2.0'
"$work/venv/bin/python" -m rl_env.container.prepare --upstream "$upstream" --toolchain "$lean" --out "$work/image-context" > "$work/context.json"
"$work/venv/bin/python" -m rl_env.export_repo2rl --repo2rl-source "$work/repo2rlenv" --upstream "$upstream" --out "$work/tasks" --bootstrap-image local/zetareplay-rh-context:d2b019f > "$work/export.json"
# Remove only ephemeral source/cache inputs after the staged runtime and task
# bundles are complete. The image context contains regular files, not links
# that require an external source checkout at build/run time.
rm -rf -- "$work/source" "$work/mathlib-cache" "$work/trace-export" "$work/lean" "$work/cache"
docker pull python:3.12-slim-bookworm
base=$(docker image inspect --format '{{index .RepoDigests 0}}' python:3.12-slim-bookworm)
docker build --build-arg BASE_IMAGE="$base" --tag local/zetareplay-rh-context:d2b019f "$work/image-context"
image_id=$(docker image inspect --format '{{.Id}}' local/zetareplay-rh-context:d2b019f)
rm -rf -- "$work/image-context"
# Build exactly one real task for non-root/offline inspection; the Harbor
# controls use the same source bundle and immutable local base.
task="$work/tasks/zr-eq-row"
docker build -t local/zetareplay-rh-isolation-test:d2b019f "$task/environment"
docker run --rm --network none --user learner local/zetareplay-rh-isolation-test:d2b019f bash -euc '
  test "$(id -u)" != 0
  test -w /workspace/proof.txt
  test ! -w /workspace
  test ! -w /workspace/Context.lean
  test ! -w /opt/lean/bin/lean
  test ! -w /opt/zr-context/prelude/Lib/Speed.olean
  test -z "$(find /opt/lean /opt/zr-context -type f ! -readable -print -quit)"
  test -z "$(find /opt/lean /opt/zr-context -type d ! -executable -print -quit)"
  test ! -e /tests/task.json
  test ! -e /solution/solve.sh
  test ! -e /workspace/.git
  test ! -e /opt/zr-context/prelude/New
  python3 -c "import socket; assert {name for _,name in socket.if_nameindex()} == {\"lo\"}"
  /opt/lean/bin/lean --version
'
# Oracle and no-op need no model/API credentials. Harbor creates fresh
# verifier environments and collects proof.txt, not an executable agent tree.
"$work/venv/bin/harbor" run -p "$task" -a nop -e docker -n 1 -k 1 -r 0 -o "$work/jobs" --job-name nop
"$work/venv/bin/harbor" run -p "$task" -a oracle -e docker -n 1 -k 1 -r 0 -o "$work/jobs" --job-name oracle
if ! "$work/venv/bin/python" -m rl_env.container.check_harbor "$work/jobs" --context "$work/context.json" --image-id "$image_id" --base-digest "$base" --output "$work/evidence.json"; then
  # Report bounded diagnostic categories only, not raw private verifier or
  # oracle output. This distinguishes integration failures from proof rejection.
  "$work/venv/bin/python" - "$work/jobs" <<'PYDIAG'
import json,sys
from pathlib import Path
for mode in ("nop","oracle"):
    for p in (Path(sys.argv[1])/mode).glob("*/result.json"):
        j=json.loads(p.read_text())
        d={"mode":mode,"exception":(j.get("exception_info") or {}).get("exception_type"),
           "verifier_mode":j.get("verifier_environment_mode")}
        for file in ("verifier/test-stdout.txt","agent/oracle.txt"):
            f=p.parent/file
            if f.is_file():
                log=f.read_text(errors="replace")
                d[file]={"present":True,"permission_denied":"Permission denied" in log,
                         "missing_file":"No such file or directory" in log,
                         "traceback":"Traceback" in log,"infrastructure_error":"infrastructure_error" in log}
                for line in log.splitlines():
                    try: result=json.loads(line)
                    except ValueError: continue
                    if isinstance(result,dict) and result.get("status") in {"solved","open","rejected_action","invalid_proof","rejected_artifact","infrastructure_error","infrastructure_or_timeout"}:
                        d[file]["status"]=result["status"]
        print(json.dumps(d))
PYDIAG
  exit 1
fi
cat "$work/evidence.json"
