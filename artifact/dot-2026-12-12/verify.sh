#!/usr/bin/env bash
# Verify the incremental Lean files using a pinned repository checkout.
set -euo pipefail
pack=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:?usage: bash verify.sh /path/to/langtonsant}" && pwd)
quick=${2:-}
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
expected=f43b78b03345244de2b113ea39b9e48c837bf8ea
if [[ $(git -C "$repo" rev-parse HEAD) != "$expected" ]] ||
   ! git -C "$repo" diff --quiet HEAD --; then
  printf 'Use a clean checkout of %s to reproduce these results.\n' "$expected" >&2
  exit 2
fi
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
(cd "$repo"; lake build +PersistA.RealInterlacing; lake build +PeriodicWordRealization; lake build +TwoCellDiagonalExtremal)
cp -a "$repo/.lake/build/lib/lean/." "$work/"
export LEAN_PATH="$work"
cp "$repo/artifact/frontiers-2026-12-08/persist-a-width/A219Parity.lean" "$work/"
cp "$repo/artifact/frontiers-2026-12-08/persist-c/"{Round62,Round63,Round64,Round65,Round66,Round67,Round68Theta,r69_rank_defs}.lean "$work/"
for dir in Front-A Front-Bprime Front-C Case-I Layers Case-II; do
  if [[ -d "$pack/$dir" ]]; then cp "$pack/$dir/"*.lean "$work/"; fi
done
mkdir -p "$work/PersistA"
cp "$pack/Interlacing/"*.lean "$work/PersistA/"
cd "$work"
# Serial, no broad target: input modules are ordered by their imports.
for f in A219Parity A321CutFreeRenewal A322CutFreeSharpWindows A323CutFreeMovingFloor A324CutFreeInterface Round62 Round63 Round64 Round65 Round66 Round67 Round68Theta r69_rank_defs Round154RankOneCorridor Round155VertexBudget WhiteBarrier BP160WhiteBarrierSix BarrierTree BarrierEscape BarrierOdd BP161WhiteBarrierEight BP162SharpWidth BP163TightStrip CaseIDiagonalBarrier CaseIDiagonalSharp CaseIDiagonalSharpAudit S120EdgeSquares S121LayerCap audit_S120EdgeSquares audit_S121LayerCap Structural100FreshWedge PersistA/MergedInterlacing PersistA/MergedScan PersistA/MergedSeparation PersistA/AuditMerged; do
  if [[ "$quick" == --quick && "$f" =~ ^BP16[123] ]]; then continue; fi
  if [[ ! -f "$f.lean" ]]; then continue; fi
  printf '\n-- %s --\n' "$f"
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "${f//\//_}.log"
  if grep -Eq 'sorryAx|ofReduceBool' "${f//\//_}.log"; then exit 1; fi
done
