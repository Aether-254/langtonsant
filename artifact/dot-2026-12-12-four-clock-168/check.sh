#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${1:?pass precompiled Lean dependencies}"
cd "$base"
sha256sum -c SHA256SUMS.txt
for f in FourHistogram FourClock168; do
 lean -j1 -M1850 -DwarningAsError=true -o "$out/$f.olean" "$f.lean" | tee "$out/$f.audit"
 diff -u "audit-$f.txt" "$out/$f.audit"
done
