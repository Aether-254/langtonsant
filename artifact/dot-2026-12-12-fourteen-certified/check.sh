#!/usr/bin/env bash
# Usage: bash check.sh --full OUT    (set absolute prior LEAN_PATH)
#        bash check.sh --audit OUT   (read-only inventory; NOT a Lean replay)
set -euo pipefail
if [[ $# != 2 || ( "$1" != --full && "$1" != --audit ) ]]; then
  echo "usage: bash check.sh --full|--audit OUT" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
(cd "$here" && sha256sum --quiet -c SHA256SUMS.txt)
base="$(dirname "$here")/dot-2026-12-12-fourteen"
if [[ "$1" = --audit ]]; then
  python3 "$here/review.py" "$2/compact-beta"
  exit
fi
: "${LEAN_PATH:?set an absolute prior LEAN_PATH for the external prerequisites}"
mkdir -p "$2"
out=$(cd "$2" && pwd)
mkdir -p "$out/imports"
export LEAN_PATH="$out/imports:$LEAN_PATH" LEAN_NUM_THREADS=1
export TABLE_JOBS=1 TABLE_MEMORY=1850
lean --version | grep -F 'version 4.36.0,'
compile() {
  local src="$base-$1" module
  shift
  (cd "$src" && sha256sum --quiet -c SHA256SUMS.txt)
  for module in "$@"; do
    (cd "$src" &&
      lean -j1 -M1850 -DwarningAsError=true -o "$out/imports/$module.olean" "$module.lean")
  done
}
compile seed FourteenSeed FourteenVisibleSeed FourteenReplay
compile driver FourteenCorner FourteenContact FourteenReturnMode FourteenShift \
  FourteenSilent FourteenSurface FourteenBelief FourteenControl FourteenCapture FourteenClosure
compile window FourteenWindowTrace FourteenWindowObserver FourteenWindowActive FourteenWindow \
  FourteenWindowRims FourteenWindowPairs FourteenWindowPulse FourteenWindowInk \
  FourteenWindowCount FourteenWindowRate
compile mask FourteenReplayMask FourteenReplayPrefix
compile fast-clip FourteenFastClip FourteenReplayBudget
compile patterns FourteenPattern FourteenBinaryNat
compile fast-pattern FourteenFastPattern
bash "$base-beta/check-beta.sh" "$base-q32-candidate" "$out" "$base-compact"
python3 "$here/review.py" "$out/compact-beta"
export LEAN_PATH="$out/compact-beta:$out/kernel:$LEAN_PATH"
(cd "$here" && lean -j1 -M1650 -DwarningAsError=true \
  -o "$out/FourteenCertifiedSpan.olean" FourteenCertifiedSpan.lean) | tee "$out/Certified.audit"
cmp "$out/Certified.audit" "$here/Certified.audit"
