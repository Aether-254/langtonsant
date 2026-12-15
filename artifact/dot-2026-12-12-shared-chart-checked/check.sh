#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${1:?supply absolute paths to precompiled dependencies}" LEAN_NUM_THREADS=1
cd "$base"
sha256sum -c SHA256SUMS.txt
while read -r f; do
  lean -j1 -M2150 -DwarningAsError=true -o "$out/$f.olean" "$f.lean" | tee "$out/$f.audit"
  ! grep -Eq 'sorryAx|ofReduceBool|error:' "$out/$f.audit"
done < build-order.txt
diff -u audit-Paired136ChartComplete.txt "$out/Paired136ChartComplete.audit"
