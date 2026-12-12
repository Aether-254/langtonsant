#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 2 ]]; then echo 'Provide precompiled dependency LEAN_PATH and a writable output directory.' >&2; exit 2; fi
prior=$1
mkdir -p "$2"
out=$(cd "$2" && pwd)
mkdir -p "$out/core"
export LEAN_PATH="$out/core:$prior" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
(cd "$here"; sha256sum -c SHA256SUMS.txt)
cp "$here/"*.lean "$out/core/"
cd "$out/core"
for f in TwelveGateVector TwelveLocalGate WesternEpisode TwelveEnergyCheck TwelveEnergyVector TwelveEnergySound   TwelveEnergyReplay TwelveEnergyWest TwelveEnergyPassage; do
  lean -j1 -M1380 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log"
done
cd "$out"
g++ -std=c++17 -O3 "$here/make_energy_rows.cpp" -o make-energy-rows
(ulimit -s 65536; ./make-energy-rows energy.bin)
echo 'a4d5aa06869d9712e82ca65f867038535afcbfbce350ba96472e8528b5919ed4  energy.bin' | sha256sum -c -
python3 "$here/make_energy.py" energy.bin generated
cd generated
python3 "$here/build_energy.py" --jobs 2 --memory 1380 --reserve 2800 | tee full.log
! grep -Eq 'sorryAx|ofReduceBool' full.log
export LEAN_PATH="$PWD:$LEAN_PATH"
cd "$out/core"
lean -j1 -M1380 -DwarningAsError=true -o TwelveEnergyWindow.olean TwelveEnergyWindow.lean
lean -j1 -M1680 -DwarningAsError=true -o EnergyWindowVerified.olean EnergyWindowVerified.lean | tee final.log
! grep -Eq 'sorryAx|ofReduceBool' final.log
diff -u "$here/axioms-EnergyWindowVerified.txt" final.log
