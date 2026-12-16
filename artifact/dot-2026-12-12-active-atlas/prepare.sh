#!/usr/bin/env bash
# Optional rebuild of the archived cover proof, not of any Cnnnn case.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 3 ]]; then
  echo "usage: bash prepare.sh RELEASE_SOURCE_ROOT NEW_OUTPUT_DIR ABSOLUTE_LEAN_PATH" >&2
  exit 2
fi
lean --version | grep -F 'version 4.36.0,'
(cd "$here"; sha256sum -c SHA256SUMS)
python3 "$here/cover-verify.py" "$1"
mkdir "$2"
out=$(cd "$2" && pwd)
cp "$here/CoverPreflight.lean" "$out/"
cd "$out"
export LEAN_PATH="$out:$3" LEAN_NUM_THREADS=1
lean -j1 -DElab.async=false -M4096 -DwarningAsError=true -o CoverPreflight.olean CoverPreflight.lean | tee CoverPreflight.log
cmp CoverPreflight.log "$here/axioms-cover.txt"
