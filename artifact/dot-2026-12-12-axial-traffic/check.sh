#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
if [[ $# != 1 ]]; then echo 'Provide precompiled TwoAxialFrame and NinePeriod LEAN_PATH.' >&2; exit 2; fi
base="$repo/artifact/dot-2026-12-12-axial-two"
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
cp "$base/"{AxialRails,AxialRailExtraction,AxialRailSearch}.lean "$base/gen_axial_rails.py" "$build/"
cp "$here/"*.lean "$here/gen_axial_top_stream.py" "$build/"
cd "$build"
export LEAN_PATH="$build:$1" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
python3 gen_axial_rails.py
sha256sum -c "$base/generated-SHA256SUMS.txt"
python3 gen_axial_top_stream.py
sha256sum -c "$here/generated-SHA256SUMS.txt"
for f in AxialRails AxialRailExtraction AxialRailGraph AxialRailSearch AxialRailTop AxialRailBottom   TwoAxialObstruction AxialRailStreaming AxialRailTopFive AxialRailTopFour AxialRailTopTwenty TwoAxialTraffic; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
for f in AuditAxialTraffic AxialMinimum; do
  lean -j1 -M1536 -DwarningAsError=true "$f.lean" | tee audit.log
  ! grep -Eq 'sorryAx|ofReduceBool' audit.log
  diff -u "$here/axioms-$f.txt" audit.log
done
