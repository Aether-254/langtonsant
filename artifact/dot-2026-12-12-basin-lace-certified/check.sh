#!/usr/bin/env bash
# bash check.sh "$prior" /path/to/empty/lace-build
set -euo pipefail
if [[ $# != 2 || -z "$1" ]]; then
  echo 'Supply an absolute LEAN_PATH with symbolic Lace + Oct-certified, and an empty output directory.' >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
prior=$1
mkdir -p "$2"
build=$(cd "$2" && pwd)
if [[ -n "$(ls -A "$build")" ]]; then echo 'The output directory must be empty.' >&2; exit 2; fi
(cd "$here"; sha256sum -c SHA256SUMS.txt; python3 -B regenerate_lace.py --direct)
lean --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$build:$prior" LEAN_NUM_THREADS=1
cd "$build"
cp "$here/"BasinLace*.lean .
for m in BasinLaceTree556 BasinLaceTree577 BasinLaceTree677 BasinLaceCertified; do
  echo "Checking $m"
  lean -j1 -M1470 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  if [[ "$m" != BasinLaceCertified && -s "$m.log" ]]; then
    echo "Unexpected diagnostics in $m.log" >&2
    exit 1
  fi
done
python3 -B "$here/audit_lace.py" BasinLaceCertified.log | tee fingerprints.txt
diff -u "$here/Expected.txt" fingerprints.txt
echo "Checked output: $build"
