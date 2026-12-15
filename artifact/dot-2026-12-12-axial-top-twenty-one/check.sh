#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo 'Supply AxialRailStreaming and its dependencies via an absolute LEAN_PATH.' >&2
  exit 2
fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/../dot-2026-12-12-axial-traffic/gen_axial_top_stream.py" "$out/"
cp "$here/../dot-2026-12-12-axial-two/gen_axial_rails.py" "$out/"
cp "$here/gen_axial_top_21.py" "$here/AuditAxialTopTwentyOne.lean" "$out/"
cd "$out"
python3 gen_axial_top_21.py
sha256sum -c "$here/generated-SHA256SUMS.txt"
for f in AxialRailTopTwentyOneFive AxialRailTopTwentyOneFour AxialRailTopTwentyOne; do
  lean -j1 -M2150 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log" || exit 1
done
lean -j1 -M2150 -DwarningAsError=true AuditAxialTopTwentyOne.lean | tee audit.log
! grep -Eq 'sorryAx|ofReduceBool' audit.log || exit 1
diff -u "$here/axioms.txt" audit.log
