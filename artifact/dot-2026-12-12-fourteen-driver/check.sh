#!/usr/bin/env bash
set -euo pipefail
p=$(cd "$(dirname "$0")" && pwd)
: "${1:?pass an absolute colon-separated prerequisite LEAN_PATH}"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
(cd "$p"; sha256sum -c SHA256SUMS.txt)
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
cp "$p/"*.lean "$out"/
cd "$out"
lean --version | grep -F 'version 4.36.0,'
for f in FourteenCorner FourteenContact FourteenReturnMode FourteenShift FourteenSilent FourteenSurface FourteenBelief FourteenControl FourteenCapture FourteenClosure; do
  lean -j1 -M1800 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log"
  if [[ -f "$p/axioms-$f.txt" ]]; then cmp "$p/axioms-$f.txt" "$f.log"; fi
done
