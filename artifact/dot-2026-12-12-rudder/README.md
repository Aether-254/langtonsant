# RUDDER: a short diagonal record gap forces a long next wait

Import `RudderNext`, namespace `LangtonsAnt.Pigment.Rudder`.
No edits are made to the trajectory. All records here are first
arrivals from the west (east heading), in one fixed quarter-turn
chart r. The input f has finite support. An initial record at o,
time t, must satisfy H = level r o > 2·radius f + 3, where the
initial sup radius includes the head. Measurements qᵢ are query
counts at (−i,i−3) strictly before t in this local chart.

## Single-record delay

For q₂=3, `fork` gives precisely three alternatives:

* q₃=0: all levels at t through t+27 are strictly below H+2.
* q₃=1: YARD gives a first east arrival at H+2 at t+20.
* q₃=2: all levels at t through t+23 are strictly below H+2.

The waits in the first and last cases are lower bounds, not claims
that the next arrival occurs or that the bounds are attained. A
westward passage through (−4,0) with a white (−3,1) is the shared
geometric constraint: even a white upturn at that corner implies
a descent by the third following update.

## Short-gap successor

Let `z : Tack.Span f r t u o p`: t is the high record above, u
is a first east arrival at p with level H+2. If u<t+22, WAKE
classifies u−t as 10, 18 or 20. In the new chart at p the **exact**
set of indices x queried at (−x,x−2) strictly before u−2 is {1}
for gaps 10 and 18, and {0,1} for gap 20 (`contacts`). Index 1
is the compulsory earlier visit to the subsequent pivot. The
last two updates into u are excluded.

Consequently the new q₂ is 3, every new qᵢ with i<0 or i≥3
vanishes, and the SILL vacancy test at u succeeds iff u−t≠20
(`footprint`). In particular all levels at u through u+27 are
strictly below H+4 (`delay`). If v is another first east arrival
at H+4 in this same chart, v≥u+28 (`next`). No examples of
particular gaps, cofinal occurrence of any gate, or eventual
standardness of f are asserted.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `WakeRoster` with transitive
imports. Six files in manifest order. All 20 printed reports use
subsets of the ordinary three axioms. Symbolic proofs only.

```bash
set -euo pipefail
sha256sum -c RUDDER.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < RUDDER.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 20
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
