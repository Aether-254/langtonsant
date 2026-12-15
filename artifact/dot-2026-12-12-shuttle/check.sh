#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
(cd "$here"; sha256sum -c SHA256SUMS)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$repo/LangtonsAnt.lean" "$here/"*.lean "$build/"
cp "$repo/artifact/dot-2026-12-12-loom/"Loom*.lean "$build/"
cd "$build"
export LEAN_PATH="$build"
for f in LangtonsAnt LoomRow LoomData LoomScan LoomTile LoomStep LoomWord LoomCross LoomBand LoomDirection ShuttlePair ShuttleEdge ShuttleWave ShuttleSeed ShuttleClip ShuttleWindow ShuttleLimit AuditShuttle; do
  lean -j1 -M2180 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cmp AuditShuttle.log "$here/axioms-shuttle.txt"
