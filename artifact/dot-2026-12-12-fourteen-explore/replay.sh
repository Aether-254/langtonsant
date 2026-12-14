#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo 'Usage: bash replay.sh EMPTY_OUTPUT' >&2
  exit 2
fi
mkdir -p "$1"
out=$(cd "$1" && pwd)
if [[ -n $(find "$out" -mindepth 1 -maxdepth 1 -print -quit) ]]; then
  echo 'Use an empty output directory.' >&2
  exit 2
fi
(cd "$here" && sha256sum -c SHA256SUMS.txt)
cd "$out"
for n in lamDump lamPareto lamAudit; do
  g++ -std=c++20 -O3 "$here/$n.cpp" -o "$n"
done
ulimit -s 32768
./lamDump >trace.log 2>&1
grep -E 'CLOSED cost=43|logged [0-9]+ nonterminal' trace.log
./lamPareto >trim.log 2>&1
grep '^total=' trim.log
sha256sum -c "$here/compact.sha256" >checks.log
./lamAudit >audit.log 2>&1
grep -F -x 'PASS q=43 rows=23098075 rides=15409696 sections=15409930 maxPrice=9 edges=52255680 active=41111105 wall=10980541 seed=164034 dead=809315' audit.log
