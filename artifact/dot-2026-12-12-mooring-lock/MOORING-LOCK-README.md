# MOORING: saturation determines the active projections

The credit demands in MOORING-INTERVAL apply to any board, with
C an upper bound on the number of distinct initially black sites
queried at times t<N. For an axis, let R,L,F be the observed
excursions and outward purse from that test. A **lock** is

    demand R L F C + demand L R F C = C.

A lock does not merely exhaust a hypothetical arithmetic allowance.
Under the active cap, `lock_eq` forces **exactly C active sites**.
The two demands are the exact numbers of distinct occupied
projections strictly inside the two respective intervals. In
particular, `interior` and `distinct_x` show that all active sites lie
in the indicated open intervals and no two share a column. The
observations may be at any times through N and in either order;
the intervals stop at those observations, not at unobserved extrema.

Only active sites are constrained on an unrestricted board. If a
list of at most C sites covers **all** initial ink, `all_used` shows
that it has length C and its membership is exactly active ink.
This stronger conclusion needs the total support cap.

`VerticalLock` uses the second coordinate, or equivalently a quarter
turn. `rooks` proves that simultaneous locks on both axes for the same
cap (possibly four different observation times) force a nonattacking
placement: no two distinct active sites share a row or a column.
No intersection of independent models is assumed; the rotation acts
on the very same trajectory and preserves initial-black status.

Import `MooringRooks`, namespace `LangtonsAnt.Foreland.Mooring`.
The lock conclusions are necessary conditions under a supplied
bound. They do not claim existence for every displayed observation
pattern.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `MooringAudit` and their transitive imports on LEAN_PATH. Compile all 3 modules in manifest order. All 13 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c MOORING-LOCK.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < MOORING-LOCK.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 13
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
