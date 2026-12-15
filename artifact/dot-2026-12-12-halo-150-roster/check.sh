#!/usr/bin/env bash
set -euo pipefail
me=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${1:?supply absolute paths to precompiled dependencies}"
cd "$me"
sha256sum -c SHA256SUMS.txt
lean -j1 -M1850 -DwarningAsError=true -o "$out/Halo150.olean" Halo150.lean | tee "$out/audit.txt"
diff -u audit-Halo150.txt "$out/audit.txt"
