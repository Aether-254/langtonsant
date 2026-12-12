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
for mod in ElevenMachine ElevenFrame ElevenPair ElevenReturn ElevenEscape ElevenCount ElevenClock ElevenWord; do
  compile "$mod"
done
python3 "$here/eleven_masks.py" generated
bash "$here/build_eleven.sh" generated | tee generated.log
if grep -Eq 'sorryAx|ofReduceBool' generated.log; then exit 1; fi
export LEAN_PATH="$build/generated:$LEAN_PATH"
compile ElevenCertified
compile ElevenAudit
diff -u "$here/axioms.txt" ElevenAudit.log
