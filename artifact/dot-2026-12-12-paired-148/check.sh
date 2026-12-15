#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${1:?pass absolute dependencies}"
cd "$base"
sha256sum -c SHA256SUMS.txt
lean -j1 -M1830 -DwarningAsError=true -o "$out/Paired148Symbolic.olean" Paired148Symbolic.lean | tee "$out/audit.txt"
diff -u audit-Paired148Symbolic.txt "$out/audit.txt"
