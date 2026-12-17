# CAPSTAN: simultaneous diameter and active-ink charge

Let p_i denote the pre-read position at time i. The initial board s may
be infinite. A is the set of **distinct** sites with s.board p = true
that occur among p_0,...,p_{N−1}, as enumerated by
`LangtonsAnt.Foreland.Plimsoll.active`. It is not the number of black
reads on the evolving board. There is no condition on the initial pose
or the order of the two observation times.

In `LangtonsAnt.Foreland.Capstan`, import `CapstanVerified`:

* `diameter`: for every i,j ≤ N,
  `42 ‖p_i − p_j‖∞ ≤ N + 615 + 320 |A|`.
  `window` applies to any offset k, using the ink on the board after
  k updates, not the board at time zero of a longer experiment.
* `signed_span`: for each choice of signed axis, replace the norm by
  absolute projected distance and |A| by D = `price` in the corresponding
  frame. If a and b are the projected extrema of p_0,...,p_N, D is the
  number of **distinct projections** of A strictly between a and b,
  excluding the projected head coordinate. See `front_iff`, `rear_iff`,
  `partition`, `cost`. A projection counts even if the active site is
  only met later than the first arrival at the extremes.
* `displacement`: `42 ‖p_N − p_0‖∞ ≤ N + 321 + 320 |A|`.
  `rates.target` also keeps only strict interior dirty columns on that
  side and recovers 16 ticks per missing column below distance 13.
* A sharper two-sided correction, `rates.rebate`, uses R and L, the
  right and left extensions from p_0 to the two observed projected
  extremes, and Z the absolute projected displacement at N. It adds
  `2(max(R,L)−Z) + 2(min(R,L)−13)₊ + 14(13−min(R,L))₊` to the
  left side of the projected bound for R+L. The same formula holds
  for two arbitrary observations whose nonnegative extensions R,L
  satisfy Z ≤ max(R,L).

**Proof.** `AxisTenTransfer` supplies the fresh-side east-entry bill
`due(r)+4(r−13)₊`, bounded below by both 11r−80 and 7r−28.
The rightward crossings strictly beyond the starting column are
counted by `flux`. Split the original path at the first arrival j
to the outermost dirty column U, which need not be a black read.
The prefix [0,j) omits U. In the suffix from j the earlier flips
are strictly west of U; any original black query is at or west of U.
Consequently clipping strictly east of U preserves the entire observed
path, including the arrival pre-read. The fresh bill applies there.
Time-additivity of flux and monotonicity in its half-line give the
charges for the whole prefix, with one shortage per dirty column plus
the initial one. This excludes all double billing of created ink.
Observation at a column is handled by first stopping there.

The outward steps in opposite directions are disjoint (`nonoverlap`).
In fact `joint` proves the exact conservation law
`4(F_right+F_left) + phase_0 = N + 2Z + phase_N`, with phase 1 for
horizontal headings, 0 otherwise. Thus each dirty projection costs
4·80 = 320, and the initial two shortages plus phase cost at most
641. The return correction saves at least twice the shorter extension;
if that extension is below 13 the seven-entry bound instead recovers
16 per missing column. This saves at least 26 in all cases, giving
615 once, not once per direction. No optimality claim is made.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `PlimsollCompass`, `FreshFees`, `AxisTenTransfer` and their transitive imports on LEAN_PATH. Compile all 11 modules in manifest order. All 41 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c CAPSTAN.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < CAPSTAN.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 41
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
