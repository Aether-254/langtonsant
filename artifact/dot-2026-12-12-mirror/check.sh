#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 2 ]]; then
  echo 'Provide precompiled dependency LEAN_PATH and an empty build directory.' >&2
  exit 2
fi
prior=$1
mkdir -p "$2"
build=$(cd "$2" && pwd)
if [[ -n "$(ls -A "$build")" ]]; then
  echo 'Refusing to use a nonempty build directory.' >&2
  exit 2
fi
(cd "$here"; sha256sum -c SHA256SUMS.txt)
lean --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$build:$prior" LEAN_NUM_THREADS=1
cp "$here/"*.lean "$build/"
cd "$build"
compile() {
  local mod="$1"
  lean -j1 -M1536 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$mod.log"; then exit 1; fi
}
for mod in MirrorCheck MirrorTracks MirrorSeed MirrorReplay MirrorColumn MirrorStable \
           MirrorGeometry MirrorSteep FlatRectangle FlatLower MirrorReduction; do
  compile "$mod"
done
g++ -std=c++17 -O3 -Wall -Wextra -pedantic -Werror "$here/mirror_rows.cpp" -o mirror-rows
./mirror-rows mirror.tsv
echo '661248f9bc354a80fe08bee9b89034ca5b28fe09a87bb9736758a4442caa4941  mirror.tsv' | sha256sum -c -
python3 "$here/make_mirror_dict.py" mirror.tsv generated
(
  cd generated
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for src in MirrorDictValues*.lean MirrorDictTable*.lean MirrorDictData.lean MirrorDictChunk*.lean MirrorDictFinal.lean; do
    echo "$src"
    lean -j1 -M1536 -DwarningAsError=true -o "${src%.lean}.olean" "$src"
  done
) | tee generated.log
if grep -Eq 'sorryAx|ofReduceBool' generated.log; then exit 1; fi
export LEAN_PATH="$build/generated:$LEAN_PATH"
compile MirrorCertified
compile MirrorAudit
diff -u "$here/axioms.txt" MirrorAudit.log
