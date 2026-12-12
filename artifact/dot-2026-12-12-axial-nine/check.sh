#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
if [[ $# != 1 ]]; then echo 'Provide a writable build directory.' >&2; exit 2; fi
mkdir -p "$1"
build=$(cd "$1" && pwd)
mkdir -p "$build/core"
(cd "$here"; sha256sum -c SHA256SUMS.txt)
(cd "$repo"; lake build +Symmetry)
cp "$here/"*.lean "$build/core/"
export LEAN_PATH="$build/core:$repo/.lake/build/lib/lean" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
cd "$build/core"
for f in AxialNineWindow AxialNineReplay AxialNinePair; do
  lean -j1 -M1450 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
cd "$build"
python3 "$here/certgen.py" generated
cd generated
python3 "$here/build_axial_nine.py" --jobs 2 | tee full.log
! grep -Eq 'sorryAx|ofReduceBool' full.log
export LEAN_PATH="$PWD:$LEAN_PATH"
cd "$build/core"
lean -j1 -M1450 -DwarningAsError=true -o AxialNineCertified.olean AxialNineCertified.lean | tee final.log
! grep -Eq 'sorryAx|ofReduceBool' final.log
diff -u "$here/axioms-AxialNineCertified.txt" final.log
