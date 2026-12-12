#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
base="$repo/artifact/dot-2026-12-12"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +Symmetry +UnitDiagonal +PeriodicWordRealization)
cp "$base-front-clock/FrontClockSearch.lean" "$base-refined-clock/"{RefinedClockSearch,RefinedClockCertificate,RefinedClock,RefinedPeriod}.lean "$build/"
cp "$base-double-record/"{DoubleRecordSearch,DoubleRecordCertificate,DoubleRecordSound,DoubleRecordPeriod}.lean "$here/"*.lean "$here/"*.py "$build/"
cd "$build"
python3 generate_prefix_clock.py
python3 generate_double_wide.py
sha256sum -c "$here/generated-sha256.txt"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in FrontClockSearch RefinedClockSearch RefinedClockCertificate RefinedClock RefinedPeriod DoubleRecordSearch DoubleRecordCertificate DoubleRecordSound DoubleRecordPeriod PrefixClockSearch PrefixClockCertificate PrefixClock DoubleRecordWideCertificate PrefixPeriod; do
  lean -j1 -M1460 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
lean -j1 -M1460 -DwarningAsError=true AuditPrefixClock.lean | tee actual.log
! grep -Eq 'sorryAx|ofReduceBool' actual.log
diff -u "$here/axioms-PrefixClock.txt" actual.log
