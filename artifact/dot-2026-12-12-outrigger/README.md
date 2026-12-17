# OUTRIGGER: a weighted full-time obstruction to distant two-mark completion

Namespace `LangtonsAnt.Pigment.Ballast`. For one fixed finite
initial state f, `Quay.Direct f 2` promises for **every** N,R
an extension of f by exactly two distinct new initial black
sites outside the radius-R sup box. The initial pose and first
N reads are unchanged; both sites are queried at times ≥N and
the edited orbit is eventually standard. This is an existence
statement, not a uniform assertion about all choices of edits.

Assume `¬Quay.Direct f 2`. Then `conditional` supplies one
threshold K (≥ twice the initial sup radius plus three) for
all the following estimates, simultaneously in all four charts.
In any one chart r write X,Y for the coordinates after inverse
quarter-turn, H=X+Y, and **S=14H+2X=16X+14Y**. Differences are
signed in this one chart. MAST's obstruction gives the exclusion
of all gaps below 24 except 20 above K, BRAIL supplies the
receipt and PENNON the 38-update successor after a 20. These
give BALLAST's local rule without assuming any successor exists.

* `Law.sharp`: from a first arrival at level H₀>K heading east
  at time t, **any** v≥t satisfies
  **S(v)−S(t) ≤ v−t+8−15·((H(v)−H₀) mod 2)**.
  The odd-gain allowance is −7, the even one +8. For positive odd
  gains, one can charge the next aligned record by time v+1.
  A horizontal clock U=2X−1 on horizontal poses and U=2X on
  vertical poses earns ≤1 per update, exactly 1 on a due-east
  step, so the one-step overshoot cancels. A vertical endpoint
  additionally refunds one unit of horizontal tax.
* `Law.frontier`: for H>K and **every time i<t** strictly below
  H, v≥t, set y=H(v)−H. Then 14y+U(v)−U(t) ≤ v−t+8+e.
  If y is even, e=0. For y odd, e=−14 if H is aligned
  ((H+1) mod 2 = the axis parity of the rotated initial state),
  and +14 otherwise. H need not be hit; t need not be a record.
* `Law.origin` gives S(v)≤v+14K+37+2X(0) at **all times**,
  with no frontier or record premise. In particular, if
  S(v)−v−2X(0) is unbounded above across times and charts then
  `excess` proves `Quay.Direct f 2`.
* `translation`: if positions satisfy p(i+P)=p(i)+(x,y)
  for all i≥T in the original coordinates, then
  **|16x+14y|≤P and |14x−16y|≤P**. These are the four signed
  rotated bounds, not a reflection-symmetric pair. In particular
  `Box.axis` gives 226|x|,226|y| ≤ 15P. A positional lag breaking
  the skew square implies `Quay.Direct f 2` by `outside`.

No orbit lacking a completion is asserted to exist, nor is any
claimed lag witnessed. Fitting this necessary square is not
sufficient for a lag. The base endpoint lemmas are abstract
implications of BALLAST's Law; only the last module uses the
two-mark obstruction to discharge it.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `BallastModel`, `FinNorth`, `WakeBelow`, `CairnShift`, `BallastTrain`, `PennonPair` and their transitive imports on LEAN_PATH. Compile all 9 modules in manifest order. All 22 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c OUTRIGGER.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < OUTRIGGER.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 22
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
