# ROOK: exact first-east-exit data for a free starting pose

Import `RookExact`; namespace `LangtonsAnt.Pigment.Rook`.
Suppose the head starts at x ≤ X−2 and arrives at x = X for the
first time at t. If its row there is Y, it faces east and on the
board at time t the column X−1 has a white-below-black pair at
rows Y−1,Y or at Y,Y+1 (`forced`). There is no initial
whiteness, strip or finite-support premise.

Conversely, any east-facing state on x = X with one of these pairs
is a first exit from a suitable start exactly three steps earlier
at x = X−2 (`three`, `exact_exit`). Every other exit-board bit
is arbitrary. The constructed starting board has finite support when
the prescribed exit board does (`finite_start`). This converse
varies the starting pose and board; it does **not** impose a fresh
column, a specified past trace or a distant initial support bound.

## Replay

Lean 4.36.0. Prebuild `LangtonsAnt`, `TimeReversal` with
transitive dependencies. The two files are in build order.
All nine reports use only subsets of the three usual axioms.

```bash
set -euo pipefail
sha256sum -c ROOK.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < ROOK.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 9
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
