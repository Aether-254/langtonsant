# WAKE: complete diagonal first-record roster through 21 updates

Import `WakeRoster`, namespace `LangtonsAnt.Pigment.Wake`.
Take any finite input f and `Tack.High f t r o`: a first east
arrival at point o, in a **fixed** quarter-turn chart r, at level
H=X+Y > 2·initial origin-centered sup radius + 3. The initial radius
includes the head. Every measurement is on the **unedited** orbit:

* qᵢ counts all queries at local (−i,i−3) strictly before t.
* The switch checks if both (−4,0) and (−4,−1) are black on the
  board just **before read t**. These are measured colors, not
  initial-white assumptions. See `switch_at` for global coordinates.

## Exact outcome

For any k<22, the first east record at H+2 in the same chart
occurs at t+k iff k agrees with `clock` (`exact_short`).

| condition | k | local displacement |
| --- | ---: | --- |
| q₂=5 | 10 | (1,1) |
| q₂=2 and the switch holds | 18 | (1,1) |
| q₂=3 and q₃=1 | 20 | (0,2) |
| all other cases | ≥22 or absent | not specified |

`hit` constructs an actual first record in the three short cases,
without assuming a later hit exists. `roster` and `capped` apply
when a next record is given. The sentinel 22 means only that no
such record occurs through index t+21. The table does not assert
that all three short cases are realized. No conclusion here about
arbitrary entrances in other directions, a different chart,
subsequent gaps, or the unmodified orbit becoming standard.

## The new q₂=2 branch

Both Q₂ visits send the head east to the pivot, so neither can
supply a west entry to (−3,−1). Reversing the last six updates proves
that (−3,−1) is white and (−3,0) is black at the record. In particular
q₃ is odd (1 or 3). Four more forced moves after the TACK retreat
put the head at (−4,0), westward, at t+8.

With the switch on, the symbolic continuation gives the first
record at t+18. With the switch off there are three retreat bounds.
The short-return obstruction is geometric: the endpoint pivot was
queried at least eight steps before the next record, so a record by
t+21 requires a previous pivot visit before local index 14.
An axis-sensitive distance bound then rules out the required return
from each of the three retreats. The other two q₂ branches use YARD.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `YardTwenty` and transitive imports.
Ten sources in manifest order, 38 audit reports (one axiom-free; all
others use subsets of the usual three). The proofs are symbolic;
no fitted trajectory, large search or experimental graph is used.

```bash
set -euo pipefail
sha256sum -c WAKE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < WAKE.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 38
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
