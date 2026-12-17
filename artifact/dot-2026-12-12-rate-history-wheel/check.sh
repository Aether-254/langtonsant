#!/usr/bin/env bash
set -euo pipefail
: "${1:?pass an absolute colon-separated Lean search path including TraceHidden and RecordCanonical and dependencies}"
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
cd "$out"
for m in WheelMode WheelPhase WheelCatalog WheelLanguage WheelMarks WheelUnique WheelCount WheelActual WheelStandard; do
  cp "$src/$m.lean" .
  lean -j1 -M1150 -DwarningAsError=true -o "$m.olean" "$m.lean" >"axioms-$m.txt" || {
    cat "axioms-$m.txt"; exit 1;
  }
  diff -u "$src/axioms-$m.txt" "axioms-$m.txt"
  cat "axioms-$m.txt"
done
