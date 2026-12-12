#!/usr/bin/env bash
# Run after the LocalRectangle import closure has been compiled.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "${1:?supply an output directory}"
out=$(cd "$1" && pwd)
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:${LEAN_PATH:?provide absolute olean directories for LocalRectangle and dependencies}"
cp "$here"/{SubbandMask,SubbandDelay,SubbandPaired,TwelveRate}.lean "$out/"
python3 "$here/make_twelve.py" "$out" > "$out/generated.sha256"
cd "$out"
diff -u "$here/Twelve-SHA256SUMS" generated.sha256
sha256sum -c "$here/Twelve-SHA256SUMS"
check() {
  local f=$1
  lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$f.log"; then exit 1; fi
  if [[ -f "$here/axioms-$f.txt" ]]; then diff -u "$here/axioms-$f.txt" "$f.log"; fi
}
check SubbandMask
check SubbandDelay
check SubbandPaired
while read -r f; do check "$f"; done < modules.txt
check TwelveRate
