#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$here"; sha256sum --check --quiet SHA256SUMS.txt)
(cd "$repo"; lake build +PackedAnt +BlankHighway +BoundedMemory +DelayedHighway +Symmetry)
cp "$base-canonical-clock/"*.lean "$build/"
cp "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in CanonicalClock Landing1 Landing2 BlankClock
do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cat Landing1.log Landing2.log BlankClock.log >result.log
grep -F 'depends on axioms:' result.log >checked.txt
diff -u "$here/axioms.txt" checked.txt
diff -u "$here/axioms.txt" result.log

