# MOORING: placement extremes and the least affordable number of cuts

Only the total width r and the number m of positive stretches are
prescribed here. This differs from MOORING-MAXIMAL, which fixes the
locations of mandatory cuts and compares arbitrarily finer splits.

For a feasible pair (r,m), the arithmetic fee over all splits has both
an exact minimum, `tariff r m` (MOORING), and an exact maximum,

    peak r m = m + fee (r−m+1) − 1.

`maximum_fee` constructs the maximum, including the special empty
split r=m=0. By `Split.dearest`, a feasible split attains it iff at most
one stretch has length greater than 1. In fact, if q stretches have
length greater than 1, `Split.price` puts the deficit from the maximum
between (q−1)₊ and 70(q−1)₊. Joining the excess lengths from the
two original stretches (2,2) or (13,13) witnesses the per-pair
constants 1 and 70. `coincide` proves that the two arithmetic extrema
are equal exactly when m≤1 or r≤m+1.

For an outward crossing budget f and at most c interior cuts, let

    needed r f = max floor( (b*r−f−1)₊ / d )

over (b,d) = (2,1), (3,3), (4,6), (5,12), (7,28), (11,80).
`affordable` proves that some such split has fee at most f iff
r≤f and needed r f≤c. `fewest` constructs a split using exactly needed
cuts under r≤f, and `exact_size` handles a prescribed feasible
stretch count rather than an upper bound.

All assertions are arithmetic: there is no assertion of physical
realizability of the placements or equality in an ant speed bound.
Import `MooringUpper` and `MooringInverse`, both in namespace
`LangtonsAnt.Foreland.Mooring`.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `MooringPremium`, `MooringMinimum` and their transitive imports on LEAN_PATH. Compile all 4 modules in manifest order. All 23 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c MOORING-COSTS.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < MOORING-COSTS.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 23
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
