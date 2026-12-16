# GULL: unconditional diagonal first-passage speed 1/11

Import `GullFront`, namespace `LangtonsAnt.Pigment.Gull`.
Take a finite input f. Fix a quarter-turn chart r and write Lᵢ for
the signed sum X+Y of the head coordinates at time i in this chart.
Radius is the initial origin-centered sup radius including the head.

## Unconditional conclusions

* `steps`: for any TACK train of n consecutive level increments
  +2 starting with Lₜ>2·radius(f)+3 and ending at u, t+22n≤u+12.
  `account` gives the finer debt: if the target is missed, a
  single final gap of 10, 18 or 20 is responsible. Thus the actual
  delay deficit is at most 12, 4 or 2 updates respectively.
* `window`: from **one** high first east record (t,o) at Lₜ,
  any later update v≥t satisfies

      11·(Lᵥ−Lₜ) ≤ v−t + (12 if Lᵥ−Lₜ is even, 2 if odd).

  No endpoint heading, further record, unboundedness, axis-aligned
  fresh edge or eventual highway is assumed. The chart stays fixed.
* `frontier`: suppose H>2·radius(f)+3 and **all** earlier i<t
  satisfy Lᵢ<H. Then 11·(Lᵥ−H) ≤ v−t + e, with e=12 if H is
  east-aligned and 22 otherwise. Aligned means (H+1)%2 equals
  axisParity of the initial state rotated into the chart.

## Why the rate is unconditional

SKATE's earlier 22-rate needed a conditional exclusion of short
openings. Here TERN pays for the 10-update gap directly: if it is
not terminal, its successor costs at least 34. The 18 and 20 gaps
each force a successor of at least 28. These pairs do not overlap.
The endpoint bound for odd increments uses FIN's fresh north
arrival: extending the observation by one step gains an entire
level, a net improvement of ten.

These inequalities do not assert sharpness. Under the stronger
hypothesis of failure of Quay.Direct f 2, SKATE and FIN still
supply a smaller universal endpoint allowance above their threshold.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `TernPair`, `SkateBounds` and
`FinFront` with transitive imports. Three sources in manifest order.
Eight strict audit reports using only the ordinary three axioms.

```bash
set -euo pipefail
sha256sum -c GULL.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < GULL.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 8
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
