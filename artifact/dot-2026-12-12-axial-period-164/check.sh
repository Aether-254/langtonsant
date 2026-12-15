#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${1:?supply absolute paths to precompiled dependencies}"
cd "$base"
sha256sum -c SHA256SUMS.txt
lean -j1 -M1850 -DwarningAsError=true -o "$out/AxialPeriod164.olean" AxialPeriod164.lean | tee "$out/audit.txt"
diff -u audit-AxialPeriod164.txt "$out/audit.txt"
