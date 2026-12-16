# REEVE: unconditional 26-update tariff per two diagonal levels

Fix a finite initial board and a quarter-turn chart. Height is x+y
in the chart. A high east record is the first hit of its height
heading east, with height strictly above twice the initial radius
plus three. A span joins such records at H and H+2. All times count
updates. A statement about a successor assumes it actually occurs.

## Two independent local obstructions

* `ReeveBare`: `Reeve.bound` at a high east record with the Sluice
  counts (q₂,q₃,q₄)=(3,0,0) gives at least 34 updates to the next
  record. `Reeve.next` obtains these counts after any gap at most 24.
* `ReeveTen`: `Reeve.gap` gives at least 42 updates after a gap of 10.
  This proof does not import the preceding 34-update bound.
* In both proofs the only remaining pivot is (−1,1), two steps
  before the putative next record. Its approach needs a white
  (−2,1). `ReeveLoop` rules out the apparent way to consume that
  site's earlier black: the lower cell would be left white, preventing
  the second northward approach four updates later. The 42-update
  proof also needs a separate case when the western corner at step 20
  was white. The return at 28 then sees black, forcing a descent
  and preventing the upper and right alternatives.

## Consequence at arbitrary later times

`Reeve.pair` in `ReevePair` combines both local bounds: any gap below
26 and its actual successor cost at least 52 updates together.
`ReeveRate.steps` supplies `t+26n ≤ u+16` on any high train gaining
2n levels. An unmatched last gap may owe 16 updates.

For every v≥t let y be the signed height change from a high east
record at t. `ReeveRate.window` gives **13y ≤ v−t + (16 if y is even,
4 if odd)**. For `ReeveRate.frontier` take H above the startup
threshold and every position strictly before t, and measure y from H.
The correction is 16 for even y; for odd y it is 4 if (H+1) mod 2
equals chart axisParity, and 28 otherwise. No receiver exclusion,
additional edit, or continued growth assumption is used. This is an
upper bound on advance, not an attained speed or a classification.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `BoomBack`, `BoomArc`, `YokeBound`,
`BoomGates`, `BoomClear`, `BoomPair`, `BoomLedger`, `BoomFront` with
transitive imports on LEAN_PATH. Compile the ten files in manifest
order. All 24 printed reports use subsets of propext, Classical.choice
and Quot.sound.

```bash
set -euo pipefail
sha256sum -c REEVE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < REEVE.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 24
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
