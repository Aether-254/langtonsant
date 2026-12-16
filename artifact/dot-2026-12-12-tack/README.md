# TACK: potential and negative Y variation of consecutive records

Import `TackShift`, namespace `LangtonsAnt.Pigment.Tack`.
Fix one rotation r for a whole block. X,Y are the coordinates of the
original point after the inverse quarter-turn, H=X+Y. Each record is
an **original**, first east arrival at its level in this chart:
all previous heights are smaller and its predecessor is one step
west. Consecutive here means the H levels differ by exactly two,
not that the times differ by two.

## From one high record to the next

Let the first record be (t,o), with H(o)>2·initial sup radius + 3.
A record (u,p) at H(o)+2 satisfies u≥t+8. Write b=1 if q₂=3 and
b=0 otherwise, where q₂ counts visits to local (−2,−1) strictly
before the record under consideration. When b=1 at t we even have
u≥t+18. These are bounds, not optimality assertions.

`Four.turns` and `Sweep.rhythm` prove the requisite local moves and
colors symbolically. The previous location (−1,0) at t−1 recurs at
t+3. When b=1, (−2,1) is queried at t+5 and t+13, and (−1,1) at
t+6. These chronology facts and the forced query at u−3 yield:

* Δ=(2,0) always gives INLET at u.
* Δ=(1,1) gives INLET or changes b from 0 to 1.
* Δ=(0,2) gives INLET or never decreases b.

Here INLET means the strict early position test `Inlet.Seen`, not a
claim about all possible ways to edit the orbit.

## Finite and cofinal consequences

Put E=X−b and debt=max(0,−ΔY). If u does not give INLET, then
E(u)−E(t)≤4·debt. This includes ΔX<0 (the lost bit is affordable)
and ΔX≥3 (ΔX+1≤4·debt). In particular E cannot increase when Y
is nondecreasing, with **no** X monotonicity hypothesis.

`Train` is a finite block of consecutive records with exact total
debt d. `Train.opening` gives a witnessed INLET record in the block
after the first if net ΔX≥4d+2. `Train.install` gives a two-active-mark
extension of the initial board, preserving N≤t+8 reads and clearing
radius R when 2R≤H(o). One finite block is not a cofinal result.

`Frequent.direct` proves `Quay.Direct f 2` from such blocks at
arbitrarily high starting levels. Conversely, failure implies one
threshold for all blocks and rotations: E gain ≤4d, X gain ≤4d+1.
For an actual series with **both** coordinates nondecreasing,
failure forces X eventually constant (`Series.stable`).

## Conditional position shifts

Suppose the original positions translate by v every P updates
after T. Require H(v)>0. `Lap.direct` needs a real consecutive block
from (t,o) to (t+P,o+v), H(o)>2·(initial head norm + T + P) and
X(v)>4d. The block then repeats cofinally with unchanged debt.
Two translated copies give net X gain ≥4·(2d)+2 and hence cofinal
openings.

If H(v)>0 and X(v)>0, an actual infinite consecutive series with
nondecreasing Y suffices (`Series.direct`). `drops` states the
contrapositive: on such a translating tail, failure of direct
two-mark extensions would force Y drops between consecutive
records at arbitrarily high levels. Neither the shift nor the
monotonicity hypothesis is asserted of arbitrary orbits.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `InletReceipt`, `SluiceLink`,
`CairnGap` and `CairnShift` with transitive imports. Twelve sources
in manifest order, 55 reports: three axiom-free; the rest use
subsets of the ordinary three axioms. No new trajectory data table.

```bash
set -euo pipefail
sha256sum -c TACK.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < TACK.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 55
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
