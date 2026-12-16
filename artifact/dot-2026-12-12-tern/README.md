# TERN: a ten-update gap carries a 34-update successor wait

Import `TernPair`, namespace `LangtonsAnt.Pigment.Tern`.
Let f be any finite initial state. In a single quarter-turn chart r,
let (t,o), (u,p), (v,q) be first east arrivals on three consecutive
eligible diagonals H, H+2, H+4. Require H > 2·radius(f)+3, with the
initial sup radius taken about the origin including the head.
Equivalently, supply `Tack.Span f r t u o p` and
`Tack.Span f r u v p q`. All steps use the unedited orbit.

* `gap`: if u=t+10, then v≥u+34.
* `pair`: if u<t+22, then v≥t+44 and v≥u+28. Every short
  first gap and its successor thus pay 22 per increment together,
  and such pairs cannot overlap.

The second span is a premise. No existence, sharpness or permanent
avoidance of a gate is inferred.

## Three-pivot argument

Use the chart centered at p at time u; all subsequent indices here
are relative to u. In the ten-gap case the earlier loop toggled its
two previously black western cells exactly once each. They are now
white at (−3,−1) and (−3,−2). RUDDER supplies the remaining conditions
for the westward pin (−4,0) at index 20 with a seven-color receipt.

If the successor gap were at most 33, its pivot would be queried
before index 26 and again before index 32 (WAKE's eight-step credit).
Every prior contact on the pivot diagonal before 26 is in
{(0,0), (−1,1), (−2,2)}. This includes the contact at index 16.

A white (−4,0) gives another west arrival there at 28. Through
index 31 that allows at most one horizontal move, insufficient for
even the nearest possible pivot. A black (−4,0) gives a lower
turn and two cases for the next bit, with all further unspecified
bits split symbolically. In every branch a pin by index 28 meets
`Far`: for **each** candidate pivot, at least one coordinate
cannot reach it by index 31. The exact two coordinate bounds
include heading corrections. RUDDER's delay, extended from the
pin using its nonpositive height, places the required final pivot
visit at or after this pin.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `RudderNext` with transitive imports.
Nine files in manifest order, twenty strict reports, all axiom-free
or using subsets of the ordinary three. No new numerical replay.

```bash
set -euo pipefail
sha256sum -c TERN.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < TERN.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 20
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
