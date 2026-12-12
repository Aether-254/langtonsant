#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +TwoCellAxial +Symmetry)
cp "$base-axial/"{AxialWindow,AxialEightMasks,AxialEight}.lean "$base-axial-frame/TwoAxialFrame.lean" "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
python3 "$here/gen_axial_rails.py"
sha256sum -c "$here/generated-SHA256SUMS.txt"
for f in AxialWindow AxialEightMasks AxialEight TwoAxialFrame
do lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean"; done
for f in AxialRails AxialRailExtraction AxialRailGraph AxialRailSearch AxialRailTop AxialRailBottom TwoAxialObstruction
do lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean"; done
lean -j1 -M1536 -DwarningAsError=true AuditAxialRails.lean | tee audit.log
! grep -Eq 'sorryAx|ofReduceBool' audit.log
diff -u "$here/axioms.txt" audit.log
