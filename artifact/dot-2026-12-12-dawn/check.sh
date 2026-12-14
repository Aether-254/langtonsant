#!/usr/bin/env bash
# Clean, independent kernel replay. Only the prebuilt dependencies come
# from the supplied path; do not include copies of Dawn modules there.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo "Usage: bash check.sh <absolute-prebuilt-LEAN_PATH>" >&2
  exit 2
fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$here/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$1" LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
python3 -B "$here/make_dawn.py"
python3 - "$here/generated.sha256" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
files = ["DawnPool.lean", *(f"DawnChecks{i}.lean" for i in range(251)), "DawnCertificate.lean"]
expected = Path(sys.argv[1]).read_text().splitlines()
actual = [f"{sha256(Path(name).read_bytes()).hexdigest()}  {name}" for name in files]
if expected != actual:
    raise SystemExit("Regenerated Dawn sources do not match generated.sha256")
print(f"Matched all {len(files)} generated Lean sources.")
PY
for f in DawnPool DawnMachine DawnStore DawnContacts DawnBounds DawnPermit DawnSolid DawnFlight DawnTrap DawnChecks{0..250} DawnCertificate DawnCertified DawnBridge DawnObstruction Dawn128Verified CompactRoster; do
  echo "Checking $f" >&2
  lean -j1 -M2900 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee actual.log
  if grep -Eq 'sorryAx|ofReduceBool' actual.log; then exit 1; fi
  case "$f" in
    DawnPool|DawnMachine|DawnChecks*) test ! -s actual.log ;;
    *) diff -u "$here/axioms-$f.txt" actual.log ;;
  esac
done
