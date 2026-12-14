#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${1:?Pass the absolute Lean path for the compiled pigment and standard-cycle proofs.}"
(cd "$here"; sha256sum -c SHA256SUMS.txt)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$here/"*.lean "$out/"
cd "$out"
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
for f in FrameRim FrameProbe FrameGuard FrameSight FrameCycle FrameTrail FrameGallery FrameBounds FrameAperture FrameOpening FrameLimit FrameTile FrameWitness FrameVerified; do
  lean -j1 -M1750 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if [[ -f "$here/axioms-$f.txt" ]]; then cmp "$here/axioms-$f.txt" "$f.log"; else test ! -s "$f.log"; fi
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log"
done
