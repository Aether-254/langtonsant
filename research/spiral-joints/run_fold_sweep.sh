#!/usr/bin/env bash
# Reproduces results/fold_sweep.txt. fold.exe arguments: m s B rows-above rows-below state-cap
cd "$(dirname "$0")" || exit 1
rustc -O -C target-cpu=native fold.rs -o fold.exe || exit 1
CAP=${CAP:-30000000}
run(){ ./fold.exe "$@" "$CAP"; }
echo "# control: must find the known 44/76 joint and nothing else"; run 2 0 4 0 0
for s in 2 -2 -6 -10 -14; do for c in "4 0 0" "4 1 0" "5 1 0" "4 0 2" "4 1 2"; do run 1 $s $c; done; done
run 1 6 6 1 0
for s in 4 -4 -8 -12; do for c in "3 0 0" "4 0 0" "4 1 0"; do run 2 $s $c; done; done
echo "# larger cap"; CAP=60000000 run 1 -2 4 1 2
