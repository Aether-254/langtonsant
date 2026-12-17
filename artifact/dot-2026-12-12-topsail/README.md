# TOPSAIL: 27 updates per two new diagonal levels

Fix a finite initial board f and one quarter-turn chart r.
Heights are the coordinate sum in that chart. A record is a
first hit of its level with east heading. The initial height
H must be strictly above twice the initial radius plus three.

* `Topsail.steps`: if a train of consecutive records begins
  at H at update t and ends at H+2n at u, then t+27n ≤ u+17.
* `Topsail.window`: from a record at H at t to any v≥t, put
  y = height(v) − H. Then 27y ≤ 2(v−t)+34 for y even, and
  27y ≤ 2(v−t)+9 for y odd. The odd case uses the next aligned
  record by v+1 only when y is positive.
* `Topsail.frontier`: if all heights before t are strictly below
  H, the same even bound holds without assuming a record at t.
  For odd y the allowance is 9 when (H+1) mod 2 agrees with the
  chart axis parity, 59 otherwise.

## Local costs and non-overlapping accounting

`Topsail.costs` combines SPRIT, PENNON, BRAIL, REEVE and
HALYARD. For any two actual consecutive record gaps beginning
with one below 28, their sum is at least 56 except possibly
(10,44) or (10,42). The former already pays 54. In the latter,
the next span **if present** costs at least 38, so the triple
costs at least 90.

`Rule.terminal` starts a charge only on a settled prefix. A
gap below 27 can leave at most 17 unpaid updates; an unpaid
pair can leave at most 2, and its successor cannot start a new
charge. `Topsail.owing` with `costs` identifies the latter pair
exactly as (10,42). The endpoint allowance is the larger debt,
not their sum. `Cap` separates this bookkeeping from the
endpoint argument lifted from BOOM.

No reachability of a specific pair, optimality, monotonicity,
future-record existence beyond the observations, or exclusion
of the two-mark edit is assumed or asserted.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `SkateBalance`, `FinNorth`, `FinFront`, `SpritVerified`, `PennonPair`, `HalyardOnly` and their transitive imports on LEAN_PATH. Compile all 9 modules in manifest order. All 22 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c TOPSAIL.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < TOPSAIL.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 22
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
