#!/bin/sh
# Compile module-mode probe copies without changing the production Lean files.
set -eu
if [ "$#" -ne 1 ]; then
    echo "Usage: sh build_rank_probe.sh /absolute/path/to/output" >&2
    exit 2
fi
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$1"
out=$(CDPATH='' cd -- "$1" && pwd)
prod=$(CDPATH='' cd -- "$here/../../lean" && pwd)
if [ "$out" = "$prod" ]; then
    echo "Use a separate output directory" >&2
    exit 2
fi
for name in ForwardApply StateSearch PremiseRank; do
    src="$here/../../lean/$name.lean"
    {
        printf 'module\n'
        sed -n '1s/^import /public meta import /p' "$src"
        printf '\npublic meta section\n'
        tail -n +2 "$src"
    } > "$out/$name.lean"
    (cd "$out"; LEAN_PATH="$out" lean -o "$name.olean" "$name.lean")
done
