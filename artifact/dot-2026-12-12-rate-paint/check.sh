#!/usr/bin/env bash
set -euo pipefail
: "${1:?pass an absolute colon-separated Lean search path including RibbonEight and dependencies}"
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
cd "$out"
for m in RibbonPaint RibbonGuard RibbonLane RibbonFlight RibbonReady RibbonDoor RibbonWest RibbonNorth RibbonScan RibbonView RibbonFilter RibbonCover RibbonProject RibbonStencil RibbonExact; do
  cp "$src/$m.lean" .
  lean -j1 -M1150 -DwarningAsError=true -o "$m.olean" "$m.lean" >"axioms-$m.txt" || {
    cat "axioms-$m.txt"; exit 1;
  }
  if [[ -f "$src/axioms-$m.txt" ]]; then
    diff -u "$src/axioms-$m.txt" "axioms-$m.txt"
  else
    test ! -s "axioms-$m.txt"
  fi
  cat "axioms-$m.txt"
done
