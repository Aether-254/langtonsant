# RIGGING: 28 updates per two new diagonal levels

Consider a finite initial board, one quarter-turn chart and the
coordinate sum in this chart. The level H must strictly exceed
twice the initial radius plus three. For a first visit to H
with east heading at update t:

* `Rigging.steps` gives t+28n ≤ u+18 along a consecutive
  first-east record train ending at H+2n at update u.
* `Rigging.window` gives 14y ≤ (v−t)+18 for even y and
  14y ≤ (v−t)+5 for odd y, at every v≥t, where
  y = height(v)−H.
* `Rigging.frontier` assumes instead that every visit strictly
  before t lies below H. The even bound is unchanged, and the
  odd allowance is 5 if (H+1) mod 2 equals the chart axis
  parity, 31 otherwise.

The asymptotic upper rate here is one level per 14 updates;
18 is a terminal allowance, not part of the rate. BOWLINE
eliminates (10,44) from TOPSAIL's three alternatives. Any
remaining pair below 56 beginning with a short gap must be
(10,42). This can leave four unpaid updates, but the next
actual span, if any, takes at least 38 and closes the triple.
Use `Rigging.rate` with TOPSAIL's `Rule.terminal` for the
disjoint accounting and `Rigging.owing` with `Topsail.costs`
and `Rigging.no44` for the precise pending pair.

There is no assumption of monotonicity, failure of an edit
trigger, or a record following the observation window.
Neither occurrence of (10,42) nor optimality is claimed.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `TopsailAssume`, `TopsailFront`, `TopsailVerified`, `BowlineClose` and their transitive imports on LEAN_PATH. Compile all 3 modules in manifest order. All 10 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c RIGGING.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < RIGGING.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 10
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
