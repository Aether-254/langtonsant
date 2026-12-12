#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
prior="$repo/artifact/dot-2026-12-12-record-speed"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$repo"; lake build +RecordPair +UnitDiagonal +TwoCellAxial)
cp "$prior/"{RecordDeadline,RecordTriple,RecordSpeed,RecordThirty}.lean "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$repo/.lake/build/lib/lean"
for f in RecordDeadline RecordTriple RecordSpeed RecordThirty RecordGate RecordGateRate RecordGateTree RecordThirtyFive; do
  lean -j1 -M1460 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
done
lean -j1 -M1460 -DwarningAsError=true AuditGate.lean | tee actual.log
! grep -Eq 'sorryAx|ofReduceBool' actual.log
diff -u "$here/axioms.txt" actual.log
