# BRAIL: complete target shelf for a gap of 26

Take a finite initial board in one fixed quarter-turn chart.
A span starts at the first hit of height H=x+y heading east,
with H strictly above twice the initial radius plus three,
and ends at the first hit of H+2, also heading east. Time counts
updates, not a read at the final record. Every statement about a
following span assumes that the corresponding record occurs.

## Exact local alternatives

For a span of exactly 26 updates, `Brail.shelf` in `BrailShelf`
proves that the closing pivot at local time 24 has horizontal
coordinate x in {0,−2,−4}. The displacement to the second record
is (x+1,1−x) in this chart. Relative to that second record,
the set of upper labels visited **strictly before the closing
pivot** is exactly {1,x+1}. Thus the surviving pairs are:

| Record shift | Upper labels |
| --- | --- |
| (1,1) | {1} |
| (−1,3) | {1,−1} |
| (−3,5) | {1,−3} |

These are necessary alternatives on actual records, not a claim
of realizability for each row. `Brail.footprint` gives q₂=3,
qᵢ=0 for every i≥3 at the target, and the SILL vacancy condition.
`Brail.cofinal` requires arbitrarily high such spans before it
infers an arbitrarily distant two-mark completion.

## Why no other contact survives

The outgoing q₂ from DAVIT forces a particular lower approach
at step 22. Working backward with the vertical speed bound, any
contact two or more columns west of the pivot must be at or before
step 16. Index 14 is excluded by the western climb. At 12 and 16
the two apparently possible origin-pivot approaches would both
reverse a horizontal entry after four updates. Its flipped color
then duplicates the previous northward turn, missing the return
deadline. After index 16 only one non-pivot alternative remains;
it violates the fresh-row double-charge exclusion.

`BrailNext` extends the common receipt to **every** first gap
below 28 and gives a successor of at least 34 updates. The
56-update pair bound stated there assumes the first gap is also
at least 22; it is not a rate over arbitrary trains.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `DavitThree`, `JibPeak`, `ReeveBare`
with transitive imports on LEAN_PATH. Compile the fourteen files in
manifest order. All 34 printed reports use subsets of propext,
Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c BRAIL.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < BRAIL.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 34
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
