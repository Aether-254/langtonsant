#!/usr/bin/env bash
set -euo pipefail
: "${1:?pass absolute precompiled dependency paths}"
base=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$1" LEAN_NUM_THREADS=1
cd "$base"
sha256sum -c SHA256SUMS.txt
for f in AxialPressureWidth AxialPressureShape AxialPeriod156 AxialPressureCertified; do
  lean -j1 -M1850 -DwarningAsError=true -o "$build/$f.olean" "$f.lean" | tee "$build/$f.audit"
  diff -u "audit-$f.txt" "$build/$f.audit"
done
