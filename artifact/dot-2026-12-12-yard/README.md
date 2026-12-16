# YARD: exact unedited ten- and twenty-step diagonal records

Import `YardTwenty`, namespace `LangtonsAnt.Pigment.Yard`.
Use the original finite orbit and a TACK `High f t r o`: an
INLET first east arrival in one fixed quarter-turn chart, at level
H > 2·initial sup radius + 3. Relative coordinates start at o.
Counts qᵢ refer to visits strictly before t at (−i,i−3).

The next eligible record, when given, is another first east arrival
at H+2 in **that same chart**. An index such as t+20 is a pre-read
time, i.e. twenty updates after the first record. No marks are added.

* q₂=5: `ten` constructs the actual next record at t+10 with
  displacement (1,1). `exact_ten` identifies any supplied next
  record with it. The eight-step BIGHT loop plus the untouched
  (0,1) determines the final two steps.
* q₂=3: `fork` gives a complete split. If q₃=1 then `twenty`
  constructs the next record at t+20 with displacement (0,2);
  if q₃≠1, no height ≥H+2 occurs at any index from t through t+21.
  Thus for **any given** next record at u, `exact_twenty` gives
  u≥t+20 and u=t+20 iff q₃=1. No q₄ test is needed: this is a
  statement about original positions, not the edited SKIFF path.

The constructions do not assume a future hit in the two positive
branches. The delay in the negative branch does not guarantee that
a later hit exists. Neither an exact q₂=2 classification nor cofinal
occurrence of any branch is asserted.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `TackSeries` and `SkiffBits`
including their transitive dependencies. Six sources in manifest
order. Of 23 reports one is axiom-free and the others use subsets
of the ordinary three axioms. Local moves follow by symbolic color
propagation; no new trajectory search is part of the proof.

```bash
set -euo pipefail
sha256sum -c YARD.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < YARD.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 23
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
