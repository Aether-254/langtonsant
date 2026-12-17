#!/usr/bin/env bash
set -euo pipefail
# LEAN_PATH argument includes ActiveCadence, the archived C0001-C0034
# modules and all their compiled prerequisites; absolute paths only.
here=$(cd "$(dirname "$0")" && pwd)
deps=${1:?usage: check.sh COMPILED_LEAN_PATH}
cd "$here"
sha256sum -c SHA256SUMS
lean --version | grep 'version 4.36.0,'
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$deps" LEAN_NUM_THREADS=1
for mod in ActiveShortTable ActiveShort AuditActiveShort; do
  lean -j1 -DElab.async=false -M1980 -DwarningAsError=true \
    -o "$out/$mod.olean" "$mod.lean" > "$out/$mod.log"
done
test ! -s "$out/ActiveShortTable.log"
test ! -s "$out/ActiveShort.log"
cmp "$out/AuditActiveShort.log" axioms-active-short.txt
cat "$out/AuditActiveShort.log"
