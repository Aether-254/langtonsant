#!/usr/bin/env bash
set -euo pipefail
: "${1:?pass an absolute colon-separated Lean search path including RibbonGain and dependencies}"
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
cd "$out"
for m in RibbonSpectrumSum RibbonSpectrumGcd RibbonSpectrumLarge RibbonSpectrumCaps RibbonSpectrumCommon RibbonSpectrumBlock RibbonSpectrumMeter RibbonSpectrumWindows RibbonSpectrumBias RibbonSpectrumAverage RibbonSpectrum; do
  cp "$src/$m.lean" .
  lean -j1 -M1150 -DwarningAsError=true -o "$m.olean" "$m.lean" >"axioms-$m.txt" || {
    cat "axioms-$m.txt"; exit 1;
  }
  diff -u "$src/axioms-$m.txt" "axioms-$m.txt"
  cat "axioms-$m.txt"
done
