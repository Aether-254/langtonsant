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
cp "$here/gen_axial_bottom_14.py" "$here/AuditAxialBottomFourteen.lean" "$out/"
cd "$out"
python3 gen_axial_bottom_14.py
sha256sum -c "$here/generated-SHA256SUMS.txt"
lean -j1 -M1536 -DwarningAsError=true -o AxialRailBottomFourteen.olean AxialRailBottomFourteen.lean | tee replay.log
! grep -Eq 'sorryAx|ofReduceBool' replay.log || exit 1
lean -j1 -M1536 -DwarningAsError=true AuditAxialBottomFourteen.lean | tee audit.log
! grep -Eq 'sorryAx|ofReduceBool' audit.log || exit 1
diff -u "$here/axioms.txt" audit.log
