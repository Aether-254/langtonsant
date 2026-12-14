#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 3 ]]; then
  echo 'Usage: bash check.sh PRIOR_LEAN_PATH ENERGY_OUTPUT EMPTY_OUTPUT' >&2
  exit 2
fi
prior=$1
energy=$(cd "$2" && pwd)
mkdir -p "$3"
out=$(cd "$3" && pwd)
if [[ -n $(find "$out" -mindepth 1 -maxdepth 1 -print -quit) ]]; then
  echo 'Use an empty output directory. See RAISED.md for resuming a kernel scan.' >&2
  exit 2
fi
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out/core:$energy/generated:$energy/core:$prior"
lean --version | grep -F 'version 4.36.0,'
(cd "$here" && sha256sum -c SHA256SUMS.txt)
(cd "$energy" && echo 'a4d5aa06869d9712e82ca65f867038535afcbfbce350ba96472e8528b5919ed4  energy.bin' | sha256sum -c -)
test -r "$energy/generated/TwelveEnergyFinal.olean"
mkdir "$out/core"
cp "$here/"TwelveRaised*.lean "$out/core/"
compile() {
  lean -j1 -M1500 -DwarningAsError=true -o "$1.olean" "$1.lean" | tee "$1.log"
  if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat' "$1.log"; then
    echo "Unexpected axiom in $1" >&2
    exit 1
  fi
}
cd "$out/core"
for f in TwelveRaisedCheck TwelveRaisedGlue TwelveRaisedGate TwelveRaisedFrame TwelveRaisedPassage TwelveRaisedWindow; do
  compile "$f"
done
cd "$out"
g++ -std=c++20 -O3 "$here/make_raised_rows.cpp" -o make-raised-rows
(ulimit -s 32768; ./make-raised-rows "$energy/energy.bin" raised.bin)
echo '82a87d3098542382e583bd6c8d39ea32415ddf0b273c1bcbbe69c514d7b3d06a  raised.bin' | sha256sum -c -
python3 "$here/make_raised.py" raised.bin generated
cd "$out/generated"
sha256sum -c "$here/Generated.sha256"
python3 "$here/build_raised.py" --jobs 1 --memory 1380 --reserve 3100
export LEAN_PATH="$out/generated:$LEAN_PATH"
cd "$out/core"
compile TwelveRaisedInstance
