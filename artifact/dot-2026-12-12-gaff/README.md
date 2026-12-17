# GAFF: the elevated pivot of a hypothetical 10→42 pair

Fix one quarter-turn chart on a finite initial board. Let the
first visits to heights H, H+2 and H+4 head east, where H is
strictly above twice the initial radius plus three. Assume
their consecutive gaps are exactly 10 and 42 updates. All
coordinates and indices below are relative to the second
record, except for the recentered receipt.

## What the conditional proof establishes

`Gaff.perch` with `panel`, `quiet` and the SPAR anchor leaves
only two possibilities at index 40: an east entry at (0,0)
or at (−2,2). The outer credit at (−4,4) is blocked at
index 32 by the originally white A₅. For the elevated pivot,
`Gaff.upper` proves the second displacement is (−1,3), the
new q₂ is 2, and gives the exact eight-bit receipt at the
third record:

* Black at (−4,−1).
* White at (−3,1), (−4,0), (−5,0), (−5,1), (−4,1),
  (−5,2), (−4,2).

The proof distinguishes visits at 28 and 36 to (−4,2);
a hypothetical extra visit at 32 would force an incompatible
turn. The north approaches to (−5,2) at 27, 31, 35 have
alternating colors. The resulting receipt forces a west
arrival at (−6,0) 24 steps after the third record, with
strictly negative relative heights at indices 1 through 29.
`Gaff.waiting` implies a **fourth** first-east record at H+6,
if it exists, needs at least 38 more updates.

This packet gives necessary conditions. It does not claim a
10→42 pair occurs or is impossible, nor does it charge the
other pivot or give a train rate.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `TernLoop`, `BoomStart`, `BoomGates`, `ReeveReach`, `BoomRepeat`, `DavitDrift`, `ReeveChord`, `BoomOuter`, `ReeveLift`, `PennonWhite`, `BoomPair`, `WakeRoster` and their transitive imports on LEAN_PATH. Compile all 25 modules in manifest order. All 47 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c GAFF.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < GAFF.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 47
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
