#!/usr/bin/env bash
# Usage: bash check_FreshWedge.sh /path/to/langtonsant [directory/with/sources]
set -euo pipefail
repo=$(cd "${1:?pass path to langtonsant checkout}" && pwd)
src=$(cd "${2:-$(dirname "$0")}" && pwd)
cd "$repo"
export LEAN_NUM_THREADS=1
lake env lean --version | grep -F 'version 4.36.0,'
lake build +PeriodicWordRealization
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$src/Structural100FreshWedge.lean" "$out/"
export LEAN_PATH="$out:$repo/.lake/build/lib/lean"
lean_bin=$(lake env which lean)
cd "$out"
for srcfile in *.lean; do
  stem=${srcfile%.lean}
  "$lean_bin" -j1 -M1536 -DwarningAsError=true -o "$stem.olean" "$srcfile" | tee "$stem.log"
  test "$(grep -c '^#print axioms ' "$srcfile")" = "$(grep -c "^'LangtonsAnt" "$stem.log")"
  ! grep -E 'sorryAx|ofReduceBool|trustCompiler' "$stem.log" || exit 1
  echo "$stem: PASS"
done
