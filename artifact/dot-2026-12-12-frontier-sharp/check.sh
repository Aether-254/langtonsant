#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
board="$repo/artifact/dot-2026-12-12-board-trace"
low="$repo/artifact/dot-2026-12-12-low-black"
hull="$repo/artifact/dot-2026-12-12-hull"
hamming="$repo/artifact/dot-2026-12-12-hamming"
four="$repo/artifact/dot-2026-12-12-hamming-four"
eight="$repo/artifact/dot-2026-12-12-low-eight"
twelve="$repo/artifact/dot-2026-12-12-low-twelve"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +PeriodicGrowthResidue +Symmetry)
cp "$board/"{BoardTraceResidue,BoardTraceDistance,BoardTraceDensity,BoardTraceInduced}.lean "$low/"{LowSnapshots,LowPartners}.lean "$hull/TraceHull.lean" "$hamming/"{HammingBall,HammingCatalogue,HammingReduce,HammingDomino,HammingOne}.lean "$four/"{HammingCorner,HammingStripe,HammingGrid,HammingThree}.lean "$eight/"{VirginPatch,VirginWall,VirginFront,VirginSides,VirginKeys}.lean "$twelve/"{VirginWidePatch,VirginWideWall,VirginWideFront,FrontierCharge}.lean "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in BoardTraceResidue BoardTraceDistance BoardTraceDensity BoardTraceInduced LowSnapshots HammingBall HammingCatalogue HammingReduce HammingDomino HammingOne TraceHull HammingCorner HammingStripe HammingGrid HammingThree LowPartners VirginPatch VirginWall VirginFront VirginSides VirginKeys VirginWidePatch VirginWideWall VirginWideFront FrontierCharge FrontierSharp AuditFrontierSharp; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
