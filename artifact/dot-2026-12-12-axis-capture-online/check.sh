#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the compiled WindowHash and AxisCapture LEAN_PATH.' >&2; exit 2; fi
lean --version | grep -F 'version 4.36.0,'
build=$(mktemp -d); trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$1"
cp "$here/"*.lean "$build/"
cd "$build"
lean -j1 -M1750 -DwarningAsError=true -o FreshCount.olean FreshCount.lean | tee axioms.log
! grep -Eq 'sorryAx|ofReduceBool' axioms.log || exit 1
diff -u "$here/axioms.txt" axioms.log
lean --run CutSmoke.lean
