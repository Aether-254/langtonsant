# BOWLINE: no 10→44 diagonal first-record gaps

For a finite initial board and a fixed quarter-turn chart,
suppose that the first visits to H, H+2 and H+4 head east
and that H strictly exceeds twice the initial radius plus
three. If the first two visits are ten updates apart then
the next two are **not** forty-four updates apart. The
public theorem is `Bowline.exclusion` in `BowlineClose`.

Use chart coordinates and indices relative to the middle
record. A hypothetical closing east pivot at index 42 needs
an earlier visit to the same site at or before 34. The only
possible site is (−1,1). SPAR's earlier contact at (−2,2)
forces a white approach at 41. The entry to (−2,0) at 40
must then head east and see black.

* If the corner (−4,0) is white at 20, its loop leaves
  (−2,0) white. Earlier visits that could change it are
  excluded at 32, and at 36 by the four-update turn test.
* If that corner is black, (−2,1) must have been visited at
  33. With the actual two intervening white reads, the path
  reaches (−4,3) heading north at 37, too high for a return
  to (−2,0) at 40.

This obstruction leaves the separate (10,42) case untouched;
it does not assert the existence of any particular pair.
The proof uses symbolic turn, color and first-passage lemmas,
not a search over trajectories.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `GaffProw`, `GaffShore`, `GaffPrior34`, `ReeveReach`, `GaffMirror`, `ReeveLift`, `HalyardTurn`, `ReeveShoulder`, `ReeveLoop`, `MastRush`, `BoomPair` and their transitive imports on LEAN_PATH. Compile all 13 modules in manifest order. All 24 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c BOWLINE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < BOWLINE.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 24
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
