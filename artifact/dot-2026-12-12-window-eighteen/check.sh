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
five="$repo/artifact/dot-2026-12-12-low-five"
six="$repo/artifact/dot-2026-12-12-low-six"
thirteen="$repo/artifact/dot-2026-12-12-low-thirteen"
sixteen="$repo/artifact/dot-2026-12-12-low-sixteen"
seventeen="$repo/artifact/dot-2026-12-12-low-seventeen"
eighteen="$repo/artifact/dot-2026-12-12-excess-eighteen"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +PeriodicGrowthResidue +Symmetry +TimeReversal +FirstContact +SingleFlipReduction)
cp "$board/"{BoardTraceResidue,BoardTraceDistance,BoardTraceDensity,BoardTraceInduced}.lean \
   "$low/"{LowSnapshots,LowPartners,LowBlockers,LowDirections,LowFloor}.lean \
   "$hull/TraceHull.lean" \
   "$hamming/"{HammingBall,HammingCatalogue,HammingReduce,HammingDomino,HammingOne}.lean \
   "$four/"{HammingCorner,HammingStripe,HammingGrid,HammingThree,HammingEscape}.lean \
   "$five/"{LowGuard,LowWall,LowCorners,LowFive}.lean \
   "$six/"{LowHalo,LowStandardGuard,LowFirstGuard}.lean \
   "$eight/"{VirginPatch,VirginWall,VirginFront,VirginSides,VirginKeys}.lean \
   "$twelve/"{VirginWidePatch,VirginWideWall,VirginWideFront,FrontierCharge,LowTwelve}.lean \
   "$fourteen/"{NotchCapTest,NotchCapSound,NotchCapRoof,NotchFlanks,NotchLight,NotchPrefix,NotchCluster}.lean "$excess/"{NotchSquareTest,NotchSquareSound}.lean \
   "$thirteen/"{NotchMask,NotchPhase,NotchBarrier,NotchStrip,NotchFrame,LowThirteen}.lean \
   "$sixteen/"{FrontierGate,FrontierGateSound,FrontierShortAData,FrontierShortACheck,FrontierShortBData,FrontierShortBCheck}.lean \
   "$sixteen/"{FrontierSixData,FrontierSixCheck,FrontierSevenData,FrontierSevenA,FrontierSevenB}.lean \
   "$sixteen/"{FrontierSevenC,FrontierSevenD,FrontierSevenCheck,FrontierSevenFrame}.lean \
   "$sixteen/"{FrontierLowerCaps,FrontierUpperCap,FrontierEight,LowSixteen}.lean \
   "$seventeen/"NotchLarge*.lean "$seventeen/LowSeventeen.lean" \
   "$eighteen/"NotchLarge*.lean "$eighteen/"Outer*.lean "$eighteen/LowEighteen.lean" \
   "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in BoardTraceResidue BoardTraceDistance BoardTraceDensity BoardTraceInduced \
  LowSnapshots LowPartners LowBlockers LowDirections LowFloor TraceHull \
  HammingBall HammingCatalogue HammingReduce HammingDomino HammingOne \
  HammingCorner HammingStripe HammingGrid HammingThree HammingEscape \
  LowGuard LowWall LowCorners LowFive LowStandardGuard LowFirstGuard \
  VirginPatch VirginWall VirginFront VirginSides VirginKeys VirginWidePatch VirginWideWall \
  VirginWideFront FrontierCharge LowTwelve \
  NotchMask NotchPhase NotchBarrier NotchStrip NotchFrame LowThirteen \
  NotchCapTest NotchSquareTest NotchSquareSound \
  FrontierGate FrontierGateSound FrontierShortAData FrontierShortACheck \
  FrontierShortBData FrontierShortBCheck FrontierSixData FrontierSixCheck FrontierSevenData \
  FrontierSevenA FrontierSevenB FrontierSevenC FrontierSevenD FrontierSevenCheck \
  FrontierSevenFrame FrontierLowerCaps FrontierUpperCap FrontierEight LowSixteen \
  NotchLargeMachine NotchLargeSound NotchLargePhase NotchLargeSplit \
  NotchLargeField NotchLargeBarrier NotchLargeTails NotchLargeStrip \
  NotchLargeCheck00 NotchLargeCheck01 NotchLargeCheck02 NotchLargeCheck03 \
  NotchLargeCheck04 NotchLargeCheck05 NotchLargeCheck06 NotchLargeCheck07 \
  NotchLargeCheck08 NotchLargeCheck09 NotchLargeCheck10 NotchLargeCheck11 \
  NotchLargeCheck12 NotchLargeCheck13 NotchLargeCheck14 NotchLargeCertificate \
  LowSeventeen \
  LowHalo NotchCapSound NotchCapRoof NotchFlanks NotchLight NotchPrefix NotchCluster \
  NotchLargePrefix NotchLargeAhead NotchLargeResidue \
  OuterGate OuterSound OuterTowerData OuterTowerA OuterTowerB OuterTowerC OuterTowerCheck \
  OuterProject OuterProject00 OuterProject01 OuterProject10 OuterProject11 \
  OuterForbidden OuterTip OuterWing OuterFlanks OuterPatch OuterCertificate \
  LowEighteen \
  WindowCluster WindowLocal WindowBound WindowEighteen AuditWindowEighteen; do
  lean -j1 -M2304 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
cmp AuditWindowEighteen.log "$here/axioms-window-eighteen.txt"
