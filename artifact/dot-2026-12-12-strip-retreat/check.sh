#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
cp "$repo/LangtonsAnt.lean" "$repo/artifact/dot-2026-12-12-front-flux/FrontFlux.lean" "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
for f in LangtonsAnt FrontFlux StripTile StripPair StripPalette StripRetreat; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
lean -j1 -M1536 -DwarningAsError=true AuditStripRetreat.lean | tee actual.log
! grep -Eq 'sorryAx|ofReduceBool' actual.log
diff -u "$here/axioms-StripRetreat.txt" actual.log
