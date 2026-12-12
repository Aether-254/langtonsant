#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
if [[ $# != 2 ]]; then
  echo 'Provide precompiled dependency LEAN_PATH and a writable build directory.' >&2
  exit 2
fi
prior=$1
mkdir -p "$2"
build=$(cd "$2" && pwd)
mkdir -p "$build/core"
(cd "$here"; sha256sum -c SHA256SUMS.txt)
export LEAN_PATH="$build/core:$prior" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
cp "$repo/artifact/dot-2026-12-12-rim-mask/DiagonalRimMask.lean" "$here/"*.lean "$build/core/"
cd "$build/core"
for f in DiagonalRimMask TwelveTriangleData TwelveTriangle TwelveGate TwelvePair TwelveBuckets TwelveRoster   TwelveGateVector TwelveRun TwelvePack TwelveReplay TwelveAdvance SpanThirteenConsequences; do
  lean -j1 -M1450 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log"
done
cd "$build"
g++ -O3 -std=c++17 -Wall -Wextra -pedantic -Werror "$here/make_twelve_rows.cpp" -o make-twelve-rows
./make-twelve-rows vector12.bin
echo '3634e49c24b9979934a2197293f185afc42c5b0e2e16e9f00e5d5785b4c1292a  vector12.bin' | sha256sum -c -
python3 "$here/make_twelve.py" vector12.bin generated
cd generated
python3 "$here/build_twelve.py" --jobs 2 --memory 1450 --reserve 2100 | tee full.log
! grep -Eq 'sorryAx|ofReduceBool' full.log
export LEAN_PATH="$PWD:$LEAN_PATH"
cd "$build/core"
lean -j1 -M1450 -DwarningAsError=true -o CertifiedWidthTwelve.olean CertifiedWidthTwelve.lean | tee final.log
! grep -Eq 'sorryAx|ofReduceBool' final.log
diff -u "$here/axioms-CertifiedWidthTwelve.txt" final.log
