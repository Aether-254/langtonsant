#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
export LEAN_NUM_THREADS=1
cd "$repo"
lean --version | grep -F 'version 4.36.0,'
(cd "$here"; sha256sum -c SHA256SUMS)
lake build +BlankHighway
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$repo/artifact/dot-2026-12-12-shuttle/"{ShuttlePair,ShuttleEdge,ShuttleWave,ShuttleSeed}.lean "$build/"
cp "$repo/artifact/dot-2026-12-12-shuttle-exact/"Shuttle*.lean "$build/"
cp "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in ShuttlePair ShuttleEdge ShuttleWave ShuttleSeed ShuttleGate ShuttleFuse ShuttleRail ShuttlePanel ShuttlePlate ShuttleExit ShuttleBody ShuttleExact ShuttleBudget ShuttleRoll ShuttleAll ShuttleTrim ShuttleFive AuditShuttleDelay; do
  lean -j1 -M2180 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cmp AuditShuttleDelay.log "$here/axioms-shuttle-delay.txt"
