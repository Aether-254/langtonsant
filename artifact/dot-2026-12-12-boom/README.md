# BOOM: diagonal advance from fresh records, without receiver exclusions

Fix a finite initial board and one quarter-turn chart throughout. Height
is x+y in that chart. A high starting site at time t is the first hit
of its height, heading east, with height strictly greater than twice
the initial radius plus three. A span joins consecutive such records
at heights H and H+2. Times count updates, including the update into
the final point but not the read at that point.

* `BoomPair` is independent of the rate proof. `Boom.gap` proves that
  after a 10-update span the next span, **if present**, takes at least
  40 updates. `Boom.pair` gives at least 50 updates for any two successive
  spans whose first gap is below 26. The first gap can be as short as
  10 in the inequalities; no example or equality case is asserted.
* To exclude 38 after 10, `BoomExtent` certifies positions and colors
  through local time 28 at the intervening record. The movement clock
  restricts the candidate pivot at 36 to two sites. Each approach needs
  a particular earlier bit to be black, with only one possible previous
  visit after the certified white. A four-update repeated approach would
  consume the wrong predecessor color (`Boom.noFour`). A separate apparent
  route touches the next level too soon and violates the first-hit premise.
* `BoomLedger`, `BoomWindow`, `BoomFront` prove generic tariff lemmas.
  For rate c, debt d, each gap is at least c−d, and a gap below c
  plus its successor must cost at least 2c. Pairing left-to-right
  leaves at most one unpaid terminal short gap. `BoomTariff` supplies
  c=25 and d=15 for every high train: `BoomRate.steps` bounds the
  time to gain 2n levels below by 25n−15.
* In `BoomVerified`, for every later v≥t let y be the **signed**
  height change from the high starting record. `BoomRate.window`
  gives **25y ≤ 2(v−t) + (30 if y even, 7 if odd)**. This includes a
  final point that need not itself be a record. `BoomRate.frontier`
  instead takes a high level H above every position strictly before t,
  with y measured from H. The additive correction is 30 for even y;
  for odd y it is 7 if (H+1) mod 2 agrees with chart axisParity, and
  53 otherwise. In the unaligned even case the two one-step shifts
  cancel. No prescribed motion, further growth, or absence of edits
  is assumed. These are upper bounds on advance, not an attained
  speed, a lower bound on escape, or a standardness criterion.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `SparBack`, `SparMiddle`, `SparBounds`,
`SparWhite`, `SparBlack`, `SparPair`, `YokeLow`, `YokeBound`, `SkateBalance`,
`FinNorth`, `FinFront` with transitive imports on LEAN_PATH. Compile
the files in manifest order. All 42 printed axiom reports use subsets
of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c BOOM.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < BOOM.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 42
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
