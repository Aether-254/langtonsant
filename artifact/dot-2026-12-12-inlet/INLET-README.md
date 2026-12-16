# INLET: one position witness for the five pre-read colors

Namespace `LangtonsAnt.Pigment.Inlet`. This replaces the BIGHT
receipt by a test on head positions. It gives an **equivalence**
at every sufficiently fresh record, not just a sufficient rule.

## Criterion

Use any quarter-turn chart `Buoy.place r o`; H = `Bight.level r o`.
In local coordinates, `Record` means all earlier positions have
x+y<0, the position at t−1 is (−1,0), and at t it is (0,0).
For the finite initial state f assume `2 * Palette.radius f + 2 < H`.
Then `Record.trigger` says BIGHT applies exactly when
**(−2,0) occurred at some i with i+4<t**. A visit at t−4 alone
does not suffice.

The earlier layer x+y=−1 cannot be entered before t−1: the first
read would be white, and therefore leave for level zero. All visits
to x+y=−2 before t−2 read white. At t−3,t−2,t−1 the three positions
are forced to be (−2,−1),(−1,−1),(−1,0). At pre-read time t the
colors at (0,−1),(−1,−1),(−1,0) are respectively white, white, black.
The color at (−2,0) reports whether it has been visited, and the color
at (−2,−1) records whether its last arrival was north or south.
The south branch would require a white read of (−2,0) at t−4 and
therefore forbids an earlier visit. These facts give `Arrival.path`.

## Consequences and limits

`Record.install` adds exactly two active initial marks, preserving the
first N reads for N ≤ t+8 and placing both beyond any radius R with
2R ≤ H. The BIGHT timing conclusions apply via `Record.trigger`.
For a fixed finite f, `cofinal` identifies unbounded position witnesses
with unbounded BIGHT receipts; `Frequent.direct` gives arbitrarily
distant two-mark attachments in the original starting pose.
`Frequent.crest` additionally assumes `Quay.Live f`.

Conversely, `exclusion` says that if direct two-mark attachment fails,
then for every sufficiently high such record any previous visit to
(−2,0) must be **exactly** at t−4. Neither cofinality nor a universal
two-mark bound is established.

## Replay

Lean 4.36.0. Prebuild `BightLoop`, `BightTrigger` and their transitive
dependencies from BIGHT. Six sources in manifest order; 34 reports
use only subsets of `propext`, `Classical.choice`, `Quot.sound`.
No width-fourteen table is used.

```bash
set -euo pipefail
sha256sum -c INLET.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < INLET.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 34
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
