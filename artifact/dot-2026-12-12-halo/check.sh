#!/usr/bin/env bash
# Clean, independent kernel replay. Only the prebuilt dependencies come
# from the supplied path; do not include copies of Halo modules there.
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
python3 -B "$here/make_halo.py"
python3 - "$here/generated.sha256" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
cards = sorted(["HaloCards9p0.lean", *(f"HaloCards10p{i}.lean" for i in range(3)),
                *(f"HaloCards11p{i}.lean" for i in range(5))])
checks = sorted(f"HaloChecks{i}.lean" for i in range(304))
files = ["HaloSites.lean", "HaloBase.lean", *cards, "HaloPool.lean",
         "HaloPrefix.lean", *checks, "HaloCertificate.lean"]
expected = Path(sys.argv[1]).read_text().splitlines()
actual = [f"{sha256(Path(name).read_bytes()).hexdigest()}  {name}" for name in files]
if expected != actual:
    raise SystemExit("Regenerated Halo sources do not match generated.sha256")
print(f"Matched all {len(files)} generated Lean sources.")
PY
for f in HaloKey HaloSites HaloBase HaloCards9p0 HaloCards10p{0..2} HaloCards11p{0..4} \
    HaloPool HaloMachine HaloBounds HaloStore HaloCredits HaloContacts HaloPermit HaloMotion \
    HaloLane HaloSolid HaloFlight HaloTrap HaloPrefix HaloChecks{0..303} HaloCertificate HaloCertified; do
  echo "Checking $f" >&2
  lean -j1 -M2900 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee actual.log
  if grep -Eq 'sorryAx|ofReduceBool' actual.log; then exit 1; fi
  case "$f" in
    HaloKey|HaloSites|HaloBase|HaloCards*|HaloPool|HaloMachine|HaloPrefix|HaloChecks*) test ! -s actual.log ;;
    *) diff -u "$here/axioms-$f.txt" actual.log ;;
  esac
done
