#!/usr/bin/env bash
set -u
MOD="$1"; DIR="$2"
G=/root/langtonsant/research/gate-logs-2026-12-09-round${ROUND:-24}
export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
SRC="/root/langtonsant/$DIR/$MOD.lean"
MD5=$(md5sum "$SRC" | cut -d' ' -f1)
S=$(date +%s)
( cd "/root/langtonsant/$DIR" && /usr/local/bin/lean -M1536 -DwarningAsError=true -o "/root/langtonsant/$DIR/$MOD.olean" "$MOD.lean" ) > "$G/$MOD.lean.log" 2>&1
E=$?
W=$(( $(date +%s) - S ))
MD5B=$(md5sum "$SRC" | cut -d' ' -f1)
{
 echo "=== $MOD ($DIR) ==="
 echo "md5_before=$MD5 md5_after=$MD5B stable=$([ "$MD5" = "$MD5B" ] && echo yes || echo NO-VOID)"
 echo "EXIT=$E wall=${W}s lines=$(wc -l < "$SRC")"
 echo "errors=$(grep -c 'error:' "$G/$MOD.lean.log" || true) memcap=$(grep -c 'excessive memory' "$G/$MOD.lean.log" || true)"
 echo "forbidden_source=$(grep -c 'sorryAx\|Lean.ofReduceBool\|^axiom \|^opaque \|native_decide\|implemented_by' "$SRC" || true)"
 echo "--- #print axioms ---"
 # Lean pretty-prints long axiom lists across several lines; a one-line grep would
 # silently truncate the set (and could hide a sorryAx further down the list).
 # Join from the declaration line until the closing bracket.
 awk '/^'\''[^'\'']+'\'' (does not depend|depends on axioms)/ { buf=$0; if (buf ~ /\]/ || buf ~ /does not depend on any axioms/) { print buf; buf="" } ; next }
      buf != "" { buf = buf " " $0; gsub(/[[:space:]]+/," ",buf); if (buf ~ /\]/) { print buf; buf="" } }
      END { if (buf != "") print buf " <UNTERMINATED>" }' "$G/$MOD.lean.log" || echo "(none emitted)"
} > "$G/$MOD.summary"
echo "$MOD EXIT=$E wall=${W}s"
