# DAVIT: the count transition across an exact 26-update gap

For a finite initial board, fix one quarter-turn chart throughout.
A span starts at the first hit of height H (x+y in this chart)
heading east, with H strictly above twice the initial radius plus
three. It ends at the first hit of H+2, also heading east. A
count at a record means the Sluice profile before that record's
read, over the entire path from the initial time. Coordinates for
each profile are relative to **its own** record.

`Davit.transition` in `DavitThree` proves that an exact 26-update
span requires **q₂=2 at the source, no WAKE two-black switch there,
and q₂=3 at the target**. Thus two consecutive 26-update spans are
impossible (`Davit.isolated`). These are necessary conditions, not
a realizability assertion or a bound on arbitrary successor gaps.

* `DavitStart` excludes the alternative long incoming sweep: it
  would have to reach the origin through two white sites in a
  horizontally saturated approach.
* With x the first coordinate of the closing pivot at local index
  24, `DavitTime` limits all possible target-Q₂ visits to indices
  −1,3,19,23 if x=0, otherwise 11,15,19,23. The −1 is the actual
  vertical predecessor one update before the source. No earlier
  visits are possible by freshness. `DavitLimit` rules out q₂=5.
* The hypothetical target q₂=2 forces a north turn after an east
  approach at index 20. The earlier credit for the pivot could
  only be at 0, 12 or 16. The origin already gives too many visits;
  16 is too late for the required detour; and the index-12
  ridge has the wrong return color. These exclusions are symbolic
  and use no trajectory enumeration.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `JibBend` and `WakeReverse`
with transitive dependencies on LEAN_PATH. Compile the thirteen
files in manifest order. All 32 printed reports use subsets of
propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c DAVIT.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < DAVIT.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 32
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
