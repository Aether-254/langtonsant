# HALYARD: the surviving receipt of a hypothetical 10→42 pair

Fix a finite initial board and one quarter-turn chart. Assume
three consecutive first visits to levels H, H+2 and H+4 arrive
east, H strictly exceeds twice the initial radius plus three,
and the two gaps are 10 and 42 updates. Use coordinates relative
to the middle record, with index 0 at its arrival.

`Halyard.only` rules out the central alternative of GAFF:
an east pivot at (0,0) at index 40 would need a white approach
at (−1,0), since (−1,1) was already visited at 6. The only
remaining route uses a black east read at (−1,−1) at 38. Its
earlier white read at 34, and the forced crossing (−2,0) at 32,
leave (−1,−2) black at 35 and put the ant at (0,−2) at 36.
That cannot precede the required (−2,−1) at 37.

Consequently the second displacement must be (−1,3), q₂ at
the third record equals 2, and GAFF's `Eight` receipt holds
there. `Halyard.delay` proves that **if a fourth first-east
record exists** at H+6 then the third gap is at least 38:
the three spans together cost at least 90 updates.

This is a necessary condition, not an existence proof for the
10→42 pair, and does not require any subsequent record unless
stated. No train rate is claimed in this packet.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `GaffProw`, `ReeveChord`, `BoomOuter`, `GaffUpper` and their transitive imports on LEAN_PATH. Compile all 7 modules in manifest order. All 15 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c HALYARD.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < HALYARD.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 15
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
