#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
prior=${1:?Pass a colon-delimited Lean dependency search path}
lean --version | grep -F 'version 4.36.0,'
sha256sum -c --strict --quiet SHA256SUMS.txt
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$prior" LEAN_NUM_THREADS=1
while read -r _ src; do
  stem=${src%.lean}
  lean -j1 -M1700 -DwarningAsError=true -o "$out/$stem.olean" "$src" | tee "$out/$stem.log"
  cmp "$out/$stem.log" "axioms-$stem.txt"
  ! grep -Eq 'sorryAx|ofReduceBool' "$out/$stem.log" || exit 1
done < order.txt
