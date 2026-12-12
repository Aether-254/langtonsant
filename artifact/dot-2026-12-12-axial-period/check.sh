#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="${1:-$(cd "$dir/../.." && pwd)}"
cd "$repo"
repo="$(pwd)"
lake build +RecordPair +UnitDiagonal +TwoCellAxial +RootTail
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$repo/.lake/build/lib/lean"
cp "$repo/artifact/dot-2026-12-12-record-speed/"{RecordDeadline,RecordTriple,RecordSpeed,RecordThirty}.lean "$out/"
cp "$repo/artifact/dot-2026-12-12-record-gates/"{RecordGate,RecordGateRate,RecordGateTree,RecordThirtyFive}.lean "$out/"
cp "$dir/"*.lean "$out/"
cd "$out"
for m in RecordDeadline RecordTriple RecordSpeed RecordThirty RecordGate RecordGateRate RecordGateTree RecordThirtyFive AxialScan AxialCuts AxialMacro AxialSound ReadTail AxialTree Axial104; do
  lean -j1 -M1460 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
lean -j1 -M1460 -DwarningAsError=true AuditAxial.lean | tee actual.log
! grep -Eq 'sorryAx|ofReduceBool' actual.log
diff -u "$dir/axioms.txt" actual.log
