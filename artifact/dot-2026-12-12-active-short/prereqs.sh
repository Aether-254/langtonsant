#!/usr/bin/env bash
set -euo pipefail
# Check all public source bytes. The optional build covers only the
# 37 modules additional to the already replayed ActivePhase closure.
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "${1:?usage: prereqs.sh RELEASE_ROOT [PHASE_LEAN_PATH NEW_DIR]}" && pwd)
cd "$here"
sha256sum -c SHA256SUMS
(cd "$root" && sha256sum -c "$here/ShortOriginals.sha256")
(cd "$root" && sha256sum -c "$here/ShortAdded.sha256")
[[ $(wc -l <ShortOriginals.sha256) == 56 ]]
[[ $(wc -l <ShortAdded.sha256) == 37 ]]
if (( $# == 1 )); then exit 0; fi
[[ $# == 3 ]]
mkdir "$3"
lib=$(cd "$3" && pwd)
mkdir "$lib/SingleBlackEarly"
export LEAN_PATH="$lib:$2" LEAN_NUM_THREADS=1
lean --version | grep 'version 4.36.0,'
while read -r hash file; do
  obj="$lib/${file%.lean}.olean"
  lean -j1 -DElab.async=false -DwarningAsError=true -M4096 \
    -R "$root" -o "$obj" "$root/$file"
done <ShortAdded.sha256
