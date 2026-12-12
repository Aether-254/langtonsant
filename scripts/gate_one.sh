#!/usr/bin/env bash
# Lead hard gate for one frontier module: compile + #print axioms audit.
# usage: gate_one.sh <dir> <File.lean>
set -u
DIR="$1"; FILE="$2"
export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:\
/root/langtonsant/scratch-codex/audit-v21/build:\
/root/langtonsant/scratch-codex/persist-a-width:\
/root/langtonsant/scratch-codex/persist-b:\
/root/langtonsant/scratch-codex/persist-bprime:\
/root/langtonsant/scratch-codex/persist-c:\
/root/langtonsant/scratch-codex/persist-d"
cd "/root/langtonsant/$DIR" || exit 3
OUT="/tmp/gate_$(basename "$FILE" .lean).log"
START=$(date +%s)
/usr/local/bin/lean -M1536 -DwarningAsError=true -o "/root/langtonsant/$DIR/$(basename "$FILE" .lean).olean" "$FILE" > "$OUT" 2>&1
EXIT=$?
END=$(date +%s)
{
  echo "=== GATE $(basename "$FILE") in $DIR ==="
  echo "EXIT=$EXIT  wall=$((END-START))s  log=$OUT"
  echo "-- errors/warnings --"
  grep -c 'error' "$OUT" || true
  echo "-- forbidden tokens in SOURCE --"
  grep -n 'sorryAx\|Lean.ofReduceBool\|^axiom \|^opaque \|native_decide\|implemented_by' "$FILE" | head -20
  echo "-- #print axioms count --"
  grep -c '#print axioms' "$FILE" || true
  echo "-- log tail --"
  tail -25 "$OUT"
} >> "/root/langtonsant/research/gate-logs-2026-12-09.txt"
echo "EXIT=$EXIT wall=$((END-START))s -> $OUT"
