# STAIRCASE: the sharp active-ink cost of a maximal diagonal endpoint

Fix a starting point o and r>0. In 2r moves, reaching
o+(r,−r) requires at least r−1 **distinct initially black sites
queried during those moves**. This holds on any starting board even
of infinite support. It is sharp for every r. The proof distinguishes
three assertions.

1. **Active cap only.** With at most r−1 active sites and no heading
   promised, the endpoint is attained iff the following receipt holds:
   start facing north; for 0≤k<r the initial color at o+(k,−k)
   is black iff k≠0, and the initial color at o+(k+1,−k) is white.
   These are exactly the queried sites. Other initial colors are free.
   The active set is precisely the r−1 interior diagonal marks.
   See `receipt_iff`, `Receipt.active_iff`, `Receipt.budget`.
2. **Total support cap.** If the whole initial black set admits a
   cover by at most r−1 points, the only starting state with this
   endpoint has those exact interior marks, no others, and heading
   north (`source_iff`). `source_receipt` and `source_small` furnish
   the explicit finite-support witness for every size.
3. **All four quadrants.** `Endpoint s d r` uses displacement
   `rotatePoint d (r,−r)`; d is the image of north. `Endpoint.lower`,
   `endpoint_active`, `family_exists` and `family_iff` give the
   corresponding lower bound, rotated receipt and unique minimum
   total-support family. In this orientation the heading at the
   minimum is d. Only quarter-turns, not reflections, are used.

The two endpoint observations alone give a MOORING lock in each
axis with cap r−1. Each axis purse is r and the forward demand is
r−1; the opposite demand is zero. Hence the minimum forces every
active site's x and y strictly interior, with distinct projections.
The x−y level rises exactly once per step and no site is reread.
This rules out the wrong initial orientation and forces the whole
east-then-south receipt. The converse is an induction over these
same initial bits, not a finite search. r=0 is allowed in the
existence and lower-bound results only where stated: no heading
can be determined from an empty run.

Import `StaircaseTurns`, namespace `LangtonsAnt.Foreland.Staircase`.
This concerns maximal displacement over a finite window; it is not
an assertion about the subsequent infinite trajectory.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `MooringRooks` and their transitive imports on LEAN_PATH. Compile all 6 modules in manifest order. All 49 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c STAIRCASE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < STAIRCASE.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 49
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
