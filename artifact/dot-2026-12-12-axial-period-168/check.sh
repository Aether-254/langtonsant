#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${1:?supply absolute paths to precompiled dependencies}"
cd "$base"
sha256sum -c SHA256SUMS.txt
lean --version | grep -F 'version 4.36.0,'
for f in AxialLower164Conditional AxialPeriod168; do
  lean -j1 -M2050 -DwarningAsError=true -o "$out/$f.olean" "$f.lean" | tee "$out/$f.audit"
  diff -u "audit-$f.txt" "$out/$f.audit"
done
