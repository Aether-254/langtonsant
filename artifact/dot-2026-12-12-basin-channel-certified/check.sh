#!/usr/bin/env bash
# Rebuild only the two-sign consequence and check its full axiom audit.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 2 || -z "$1" ]]; then
  echo 'Supply the prerequisites LEAN_PATH and an empty output directory.' >&2
  exit 2
fi
prior=$1
mkdir -p "$2"
build=$(cd "$2" && pwd)
if [[ -n "$(ls -A "$build")" ]]; then
  echo 'Refusing to use a nonempty output directory.' >&2
  exit 2
fi
(cd "$here" && sha256sum --quiet -c SHA256SUMS.txt)
lean --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$build:$prior" LEAN_NUM_THREADS=1
cd "$build"
for m in BasinChannelCertified AuditBasinChannelCertified; do
  python3 -B -c 'import shutil,sys
if shutil.disk_usage(".").free < 1536*1024**2: sys.exit("Require at least 1.5 GiB free disk")'
  cp "$here/$m.lean" .
  lean -j1 -M1470 -DwarningAsError=true -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
    { cat "$m.log"; exit 1; }
done
test ! -s BasinChannelCertified.log
sha256sum --quiet -c "$here/Audit.sha256"
test "$(wc -l <AuditBasinChannelCertified.log)" = 3
cat AuditBasinChannelCertified.log
