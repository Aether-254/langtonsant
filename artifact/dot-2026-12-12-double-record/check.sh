#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
clock="$repo/artifact/dot-2026-12-12-front-clock"
refined="$repo/artifact/dot-2026-12-12-refined-clock"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +Symmetry +UnitDiagonal +PeriodicWordRealization)
cp "$clock/FrontClockSearch.lean" "$refined/"{RefinedClockSearch,RefinedClockCertificate,RefinedClock,RefinedPeriod}.lean "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in FrontClockSearch RefinedClockSearch RefinedClockCertificate RefinedClock RefinedPeriod DoubleRecordSearch DoubleRecordCertificate DoubleRecordSound DoubleRecordPeriod; do
  lean -j1 -M1400 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
lean -j1 -M1400 -DwarningAsError=true AuditDoubleRecord.lean | tee axioms.actual
! grep -Eq 'sorryAx|ofReduceBool' axioms.actual
diff -u "$here/axioms-DoubleRecord.txt" axioms.actual
