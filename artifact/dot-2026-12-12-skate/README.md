# SKATE: amortized speed of diagonal first records

Import `SkateBounds`, namespace `LangtonsAnt.Pigment.Skate`.
Take a finite input f and a `Tack.Train` from (t,o) to (u,p): in a
single quarter-turn chart r, each vertex is the **first** arrival
at its level H=X+Y, from the west; successive levels increase by two.
No monotonicity of X or Y, or bound on TACK's downward variation,
is required. All observations are on the unedited orbit.

## Conclusions

* `nineteen_steps`: for n increments, if H(o)>2·radius(f)+3, then
  t+19n ≤ u+9. The initial sup radius includes the head. Equivalently
  `nineteen` bounds 19·(H(p)−H(o)) by 2·(u−t)+18.
* `twenty_two`: **conditional on failure of Quay.Direct f 2**, one
  finite threshold K works for all charts and all trains starting
  at H(o)>K. Then t+22n ≤ u+2. This is not a claim that such a
  failure or an extremal orbit exists.

## Accounting

`Rule.pair` shows that any gap below rate c is followed, if another
gap exists, by a gap of at least 28. The two pay at least 2c.
Such pairs cannot overlap: the second gap is never short. For
c=19 the minimum individual wait is 10. Under the conditional
exclusion of SILL openings at all sufficiently high records, waits
10 and 18 cannot occur because they force SILL at their successor,
so the minimum becomes 20 and c=22 is affordable.

`Rule.terminal` states the exact endpoint alternative. Every start,
even a zero-step train, is settled. A train whose combined wait is
below target has an actual settled prefix followed by a single
unmatched short gap. This last gap may leave at most 9 or 2
updates unpaid, respectively. No assumption of further progress
is used to drop this correction.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `RudderNext` with transitive
imports. Three sources in manifest order, ten strict audit reports
using only subsets of the ordinary three axioms.

```bash
set -euo pipefail
sha256sum -c SKATE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < SKATE.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 10
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
