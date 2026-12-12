#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the precompiled dependencies in LEAN_PATH.' >&2; exit 2; fi
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$1"
lean --version | grep -F 'version 4.36.0,'
cp "$here/../dot-2026-12-12-axial-traffic/gen_axial_top_stream.py" "$here/gen_axial_bottom_13.py" "$build/"
cp "$here/../dot-2026-12-12-axial-two/gen_axial_rails.py" "$build/"
cp "$here/"*.lean "$build/"
cd "$build"
python3 gen_axial_bottom_13.py
sha256sum -c "$here/generated-SHA256SUMS.txt"
lean -j1 -M1536 -DwarningAsError=true -o AxialRailBottomThirteen.olean AxialRailBottomThirteen.lean
lean -j1 -M1536 -DwarningAsError=true -o TwoAxialSaturation.olean TwoAxialSaturation.lean
for f in AuditTwoAxialSaturation AxialMinimum148 AxialWidthTight AxialWidthAt148; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
  diff -u "$here/axioms-$f.txt" "$f.log"
done
