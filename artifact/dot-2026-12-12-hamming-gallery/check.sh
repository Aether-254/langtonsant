#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
board="$repo/artifact/dot-2026-12-12-board-trace"
low="$repo/artifact/dot-2026-12-12-low-black"
hull="$repo/artifact/dot-2026-12-12-hull"
hamming="$repo/artifact/dot-2026-12-12-hamming"
four="$repo/artifact/dot-2026-12-12-hamming-four"
scales="$repo/artifact/dot-2026-12-12-hamming-scales"
contact="$repo/artifact/dot-2026-12-12-contact-power"
ridge="$repo/artifact/dot-2026-12-12-ridge"
r4="$repo/artifact/dot-2026-12-12-hamming-r4"
r7="$repo/artifact/dot-2026-12-12-hamming-r7"
latch="$repo/artifact/dot-2026-12-12-hamming-latch"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +PeriodicGrowthResidue +Symmetry)
cp "$board/"{BoardTraceResidue,BoardTraceDistance,BoardTraceDensity,BoardTraceInduced}.lean "$low/LowSnapshots.lean" "$hull/TraceHull.lean" "$hamming/"{HammingBall,HammingCatalogue,HammingReduce,HammingDomino,HammingOne,HammingSparse,HammingMass}.lean "$four/"{HammingCorner,HammingStripe,HammingGrid,HammingThree}.lean "$scales/"Scale*.lean "$contact/ContactBlock.lean" "$ridge/"Ridge*.lean "$r4/"Rail*.lean "$r7/"Rail*.lean "$latch/"Latch*.lean "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in BoardTraceResidue BoardTraceDistance BoardTraceDensity BoardTraceInduced LowSnapshots HammingBall HammingCatalogue HammingReduce HammingDomino HammingOne HammingSparse HammingMass TraceHull HammingCorner HammingStripe HammingGrid HammingThree ScaleFreeze ScaleRank ScaleCorners ScalePatterns ScaleKeys ScaleBound ScalePower ContactBlock RidgeTape RidgeFlat RidgeShift RidgeTrace RidgeWall RailGate RailRack RailThin RailClassify RailOrder RailFour RailMasks RailParity RailEdge RailWing RailLight RailBend RailMesh RailBilling RailSeven LatchRank LatchCode LatchScale LatchGrowth LatchEnvelope LatchPower LatchInverse GalleryCount GalleryThreshold GalleryLevel GalleryMean AuditGallery; do
  lean -j1 -M1900 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cmp AuditGallery.log "$here/axioms-gallery.txt"
