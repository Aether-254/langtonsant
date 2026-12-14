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
fourteen="$repo/artifact/dot-2026-12-12-low-fourteen"
excess="$repo/artifact/dot-2026-12-12-excess-fourteen"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +PeriodicGrowthResidue +Symmetry +TimeReversal +FirstContact +SingleFlipReduction)
cp "$board/"{BoardTraceResidue,BoardTraceDistance,BoardTraceDensity,BoardTraceInduced}.lean \
   "$low/"{LowSnapshots,LowPartners,LowBlockers,LowDirections,LowFloor}.lean \
   "$hull/TraceHull.lean" \
   "$hamming/"{HammingBall,HammingCatalogue,HammingReduce,HammingDomino,HammingOne}.lean \
   "$four/"{HammingCorner,HammingStripe,HammingGrid,HammingThree}.lean \
   "$eight/"{VirginPatch,VirginWall,VirginFront,VirginSides,VirginKeys}.lean \
   "$twelve/"{VirginWidePatch,VirginWideWall,VirginWideFront,FrontierCharge,LowTwelve}.lean \
   "$fourteen/NotchCapTest.lean" "$excess/"{NotchSquareTest,NotchSquareSound}.lean \
   "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in BoardTraceResidue BoardTraceDistance BoardTraceDensity BoardTraceInduced \
  LowSnapshots LowPartners LowBlockers LowDirections LowFloor TraceHull \
  HammingBall HammingCatalogue HammingReduce HammingDomino HammingOne \
  HammingCorner HammingStripe HammingGrid HammingThree \
  VirginPatch VirginWall VirginFront VirginSides VirginKeys VirginWidePatch VirginWideWall \
  VirginWideFront FrontierCharge LowTwelve NotchCapTest NotchSquareTest NotchSquareSound \
  FrontierGate FrontierGateSound FrontierShortAData FrontierShortACheck \
  FrontierShortBData FrontierShortBCheck FrontierSixData FrontierSixCheck FrontierSevenData \
  FrontierSevenA FrontierSevenB FrontierSevenC FrontierSevenD FrontierSevenCheck \
  FrontierSevenFrame FrontierLowerCaps FrontierUpperCap FrontierEight LowSixteen AuditLowSixteen; do
  lean -j1 -M2048 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cmp AuditLowSixteen.log "$here/axioms-low-sixteen.txt"
