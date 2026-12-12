#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
board="$repo/artifact/dot-2026-12-12-board-trace"
low="$repo/artifact/dot-2026-12-12-low-black"
hull="$repo/artifact/dot-2026-12-12-hull"
hamming="$repo/artifact/dot-2026-12-12-hamming"
four="$repo/artifact/dot-2026-12-12-hamming-four"
five="$repo/artifact/dot-2026-12-12-low-five"
six="$repo/artifact/dot-2026-12-12-low-six"
eight="$repo/artifact/dot-2026-12-12-low-eight"
twelve="$repo/artifact/dot-2026-12-12-low-twelve"
thirteen="$repo/artifact/dot-2026-12-12-low-thirteen"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +PeriodicGrowthResidue +Symmetry +TimeReversal +FirstContact +SingleFlipReduction)
cp "$board/"{BoardTraceResidue,BoardTraceDistance,BoardTraceDensity,BoardTraceInduced}.lean "$low/"{LowSnapshots,LowPartners,LowBlockers,LowDirections,LowFloor}.lean "$hull/TraceHull.lean" "$hamming/"{HammingBall,HammingCatalogue,HammingReduce,HammingDomino,HammingOne}.lean "$four/"{HammingCorner,HammingStripe,HammingGrid,HammingThree,HammingEscape}.lean "$five/"{LowGuard,LowWall,LowCorners,LowFive}.lean "$six/"{LowHalo,LowStandardGuard,LowFirstGuard}.lean "$eight/"{VirginPatch,VirginWall,VirginFront,VirginSides,VirginKeys}.lean "$twelve/"{VirginWidePatch,VirginWideWall,VirginWideFront,FrontierCharge,LowTwelve}.lean "$thirteen/"{NotchMask,NotchPhase,NotchBarrier,NotchStrip,NotchFrame,LowThirteen}.lean "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in BoardTraceResidue BoardTraceDistance BoardTraceDensity BoardTraceInduced LowSnapshots HammingBall HammingCatalogue HammingReduce HammingDomino HammingOne TraceHull HammingCorner HammingStripe HammingGrid HammingThree HammingEscape LowPartners LowBlockers LowDirections LowFloor LowGuard LowWall LowCorners LowFive LowHalo LowStandardGuard LowFirstGuard VirginPatch VirginWall VirginFront VirginSides VirginKeys VirginWidePatch VirginWideWall VirginWideFront FrontierCharge LowTwelve NotchMask NotchPhase NotchBarrier NotchStrip NotchFrame LowThirteen NotchCapTest NotchCapSound NotchCapRoof NotchFlanks NotchLight NotchPrefix NotchCluster LowFourteen InterfaceFourteen AuditLowFourteen; do
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
# Optional: use a prebuilt singleton family, never build it implicitly.
if [[ "${LOW_FOURTEEN_RELEASE:-0}" == 1 ]]; then
  test -f "$repo/.lake/build/lib/lean/SingleBlackTheorem.olean" || {
    echo 'Full bridge requires prebuilt SingleBlackTheorem.olean; see lakefile.toml for bounded build instructions' >&2
    exit 2
  }
  cat > ReleaseFourteen.lean <<'LEAN'
import SingleBlackTheorem
import LowFourteen

/-!
# Full integration with the release singleton theorem

Loading this file also loads the release's complete single-cell proof
family. It is not part of the lightweight checker.
-/
namespace LangtonsAnt.LowBlack

theorem eventual_fourteen (s : State) : Floor s 14 :=
  eventual_fourteen_of_single s singleBlackAt_standard

#print axioms LangtonsAnt.LowBlack.eventual_fourteen

end LangtonsAnt.LowBlack
LEAN
  lean -j1 -M1536 -DwarningAsError=true ReleaseFourteen.lean | tee ReleaseFourteen.log
  if grep -Eq 'sorryAx|ofReduceBool' ReleaseFourteen.log; then exit 1; fi
fi
