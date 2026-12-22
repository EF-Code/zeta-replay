#!/usr/bin/env bash
set -euo pipefail
phase="$1"
base="$2"
repo="$(cd "$(dirname "$0")/.." && pwd)"
mkdir -p "$base"/{engine,results}
cd "$repo"
export PATH="$base/lean-4.34.0-linux/bin:$PATH"
export XDG_CACHE_HOME="$base/cache"
export LEAN="$base/lean-4.34.0-linux/bin/lean"
export MOD="$base/engine"
export OUT="$base/results"
export PN="$base/proofnet"
if [[ "$phase" == setup ]]; then
  curl -fsSL --retry 2 --max-time 480 -o "$base/lean.tar.zst" https://github.com/leanprover/lean4/releases/download/v4.34.0/lean-4.34.0-linux.tar.zst
  test "$(stat -c%s "$base/lean.tar.zst")" -eq 580367391
  tar --zstd -xf "$base/lean.tar.zst" -C "$base"
  rm "$base/lean.tar.zst"
  "$LEAN" --version
  git init "$PN"
  git -C "$PN" fetch --depth 1 https://github.com/marcusm117/ProofNet-Verified.git 57c4e00534b242138713909050dcaf2162e34c4b
  git -C "$PN" checkout --detach FETCH_HEAD
  test "$(git -C "$PN" rev-parse HEAD)" = 57c4e00534b242138713909050dcaf2162e34c4b
  mapfile -t modules < <(python -c 'from discovery.textbook_transfer import MODULES; print("\n".join(MODULES))')
  (cd "$PN"; lake exe cache get "${modules[@]}"; test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 5ed2965256430c3649e86755f9576b54eca72435; lake env printenv LEAN_PATH) > "$base/lake-setup.log"
  (cd "$PN"; lake env printenv LEAN_PATH) > "$base/lean-path"
  export LEAN_PATH="$MOD:$(cat "$base/lean-path")"
  for module in FullProofAudit ProofIndex ProofSearch; do
    "$LEAN" -o "$MOD/$module.olean" "discovery/$module.lean"
  done
  python - <<'PY'
import os, json, gzip
from pathlib import Path
from discovery.symbolic_portfolio import frozen
from discovery import textbook_transfer as prior
root=Path(os.environ['PN']); out=Path(os.environ['OUT'])
selected=frozen(root)
archived=json.loads(gzip.decompress(Path('experiments/symbolic-portfolio/cohort.json.gz').read_bytes()))
assert selected==archived and len(selected)==24
(out/'cohort.json').write_text(json.dumps(selected,ensure_ascii=False,indent=2))
Path(os.environ['MOD'],'Index.lean').write_text('import ProofIndex\n'+prior.IMPORTS+'\nzr_export_index '+json.dumps(str(Path(os.environ['MOD'],'index.jsonl')))+'\n')
PY
  "$LEAN" "$MOD/Index.lean"
elif [[ "$phase" == calibration ]]; then
  export LEAN_PATH="$MOD:$(cat "$base/lean-path")"
  python - <<'PY'
import gzip,json,os
from pathlib import Path
from discovery import frontier_proof as fp
from discovery import extraction_calibration as cal
cohort=json.loads(gzip.decompress(Path('experiments/frontier-proofs/cohort.json.gz').read_bytes()))
row=next(r for r in cohort if r['case']=='proofnet-264')
data=json.loads(gzip.decompress(Path('experiments/frontier-proofs/gpu-8b/proofnet-264.json.gz').read_bytes()))
proof=cal.normalized_candidate(data['raw'],row)
assert proof is not None
out=Path(os.environ['OUT'])
r=fp.check(row,proof,os.environ['LEAN'],out,dict(os.environ))
(out/'calibration-replay.json').write_text(json.dumps({'case':row['case'],'scope':'development calibration, not a new independent result','verification':r},indent=2))
print(r['state'],r['verified'],flush=True)
PY
elif [[ "$phase" == portfolio ]]; then
  export LEAN_PATH="$MOD:$(cat "$base/lean-path")"
  python -m discovery.symbolic_portfolio --lean "$LEAN" --modules "$MOD" --proofnet "$PN" --index "$MOD/index.jsonl" --out "$OUT/portfolio"
else
  exit 2
fi
