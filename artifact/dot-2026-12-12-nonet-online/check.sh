#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then echo 'Provide the compiled CutSearch and NonetCapture LEAN_PATH.' >&2; exit 2; fi
lean --version | grep -F 'version 4.36.0,'
out=$(mktemp -d); trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$1"
cp "$here/"*.lean "$out/"
cd "$out"
python3 "$here/make_nonet_witness.py" regenerated.lean
diff -u NonetSnapshot.lean regenerated.lean
for part in Online Witness Snapshot; do
  m="Nonet$part"
  lean -j1 -M1850 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$m.log" || exit 1
  diff -u "$here/axioms-${part,,}.txt" "$m.log"
done
lean -j1 -M1400 --run NonetSmoke.lean
