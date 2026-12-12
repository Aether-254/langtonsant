#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
test "$#" = 1
work=$(cd "$1" && pwd)
test -f "$work/short-window-deps/ShortWindowCertified.olean"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$repo/artifact/dot-2026-12-12-effective/DiagonalColumnPeriodBound.lean" "$here/SpanTwelveRims.lean" "$here/SpanTwelveInk.lean" "$build/"
cd "$build"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$build:$work/short-window-deps:$work/footprint-deps:$work/deps:$work/generated:$work/cap-proof:$repo/.lake/build/lib/lean"
lean --version | grep -F 'version 4.36.0,'
lean -j1 -M1450 -DwarningAsError=true -o DiagonalColumnPeriodBound.olean DiagonalColumnPeriodBound.lean
lean -j1 -M1450 -DwarningAsError=true -o SpanTwelveRims.olean SpanTwelveRims.lean | tee audit.actual
! grep -Eq 'sorryAx|ofReduceBool' audit.actual
diff -u "$here/axioms-SpanTwelveRims.txt" audit.actual
lean -j1 -M1450 -DwarningAsError=true -o SpanTwelveInk.olean SpanTwelveInk.lean | tee audit.actual
! grep -Eq 'sorryAx|ofReduceBool' audit.actual
diff -u "$here/axioms-SpanTwelveInk.txt" audit.actual
