#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the compiled traffic prerequisite LEAN_PATH.' >&2; exit 2; fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d); trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/ShortTraffic.lean" "$out/"
cd "$out"
lean -j1 -M2000 -DwarningAsError=true -o ShortTraffic.olean ShortTraffic.lean | tee audit.log
! grep -Eq 'sorryAx|ofReduceBool' audit.log
diff -u "$here/axioms.txt" audit.log
