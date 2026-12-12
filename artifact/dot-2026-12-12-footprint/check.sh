#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
if [[ $# -lt 1 || $# -gt 2 || "${2:-}" != "" && "${2:-}" != --full ]]; then
  printf 'Usage: %s CERTIFIED_WORK_DIRECTORY [--full]\n' "$0" >&2
  exit 2
fi
work=$(cd "$1" && pwd)
full="${2:-}"
test -f "$work/deps/CertifiedWidthTen.olean"
test -f "$work/generated/RosterDictFinal.olean"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
mkdir -p "$work/footprint-deps"
cp "$here/"*.lean "$work/footprint-deps/"
export LEAN_PATH="$work/footprint-deps:$work/deps:$work/generated:$repo/.lake/build/lib/lean"
(
  cd "$work/footprint-deps"
  for f in TenFootprint FootprintWindow TenCapFast FootprintGap; do
    lean -j1 -M1450 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
    if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
  done
)
if [[ "$full" == --full ]]; then
  if [[ ! -f "$work/cap-proof/FootprintFinal.lean" ]]; then
    python3 "$here/make_caps.py" "$work/cap-proof"
  fi
  (cd "$work/cap-proof"; python3 "$here/build_caps.py" --jobs 3)
fi
