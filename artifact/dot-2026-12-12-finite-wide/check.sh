#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
if [[ $# != 3 ]]; then
  echo 'Provide precompiled dependency LEAN_PATH, completed width-twelve build, and writable output directory.' >&2
  exit 2
fi
prior=$1
base=$(cd "$2" && pwd)
mkdir -p "$3"
build=$(cd "$3" && pwd)
mkdir -p "$build/core"
(cd "$here"; sha256sum -c SHA256SUMS.txt)
export LEAN_PATH="$build/core:$base/generated:$base/core:$prior" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
cp "$here/"*.lean "$build/core/"
cp "$repo/artifact/dot-2026-12-12-certified-width-twelve/make_twelve.py" "$here"/{make_twelve_cost,build_twelve_cost}.py "$build/"
cd "$build/core"
for f in TwelveReplay TwelveAdvance TwelveLocalGate TwelveTimed TwelvePassage TwelveRawCost TwelveDetectorAdapter SpanFourteenRims; do
  lean -j1 -M1450 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log"
done
cd "$build"
python3 make_twelve_cost.py "$base/vector12.bin" costs --size 2048 --piece 64
cd costs
python3 ../build_twelve_cost.py --jobs 2 --reserve 3300 --memory 1450 | tee full.log
! grep -Eq 'sorryAx|ofReduceBool' full.log
export LEAN_PATH="$PWD:$LEAN_PATH"
cd "$build/core"
lean -j1 -M1450 -DwarningAsError=true -o CertifiedWideWindow.olean CertifiedWideWindow.lean | tee final.log
! grep -Eq 'sorryAx|ofReduceBool' final.log
diff -u "$here/axioms-CertifiedWideWindow.txt" final.log
