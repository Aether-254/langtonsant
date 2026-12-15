#!/usr/bin/env bash
set -euo pipefail
: "${1:?pass an absolute colon-separated Lean search path including PassageEnclosed and dependencies}"
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$1" LEAN_NUM_THREADS=1
cd "$out"
cp "$src/"*.lean .
python3 -B "$src/make_pulse.py"
sha256sum -c "$src/generated-pulse.sha256"
for m in PulseWindows PulseView PulseClock PulseTrain PulseRate PulseSketch PulseCorner PulseMachine PulseTag PulseWalk PulseGeometry PulseWarm PulseLink PulseLag0 PulseLag2 PulseLag4 PulseLag6 PulseLag8 PulseLag10 PulseCertificate PulseVerified; do
  case "$m" in
    PulseLag*|PulseCertificate|PulseVerified) mem=1600 ;;
    *) mem=1150 ;;
  esac
  lean -j1 -M"$mem" -DwarningAsError=true -o "$m.olean" "$m.lean" >"axioms-$m.txt" || {
    cat "axioms-$m.txt";exit 1;
  }
  if grep -Eq 'sorryAx|ofReduceBool' "axioms-$m.txt";then exit 1;fi
  if [[ "$m" = PulseMachine ]]; then
    test ! -s "axioms-$m.txt"
  else
    diff -u "$src/axioms-$m.txt" "axioms-$m.txt"
  fi
  cat "axioms-$m.txt"
done

