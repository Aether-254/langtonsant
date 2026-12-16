# DINGHY: a three-mark input using SKIFF, with sharp prefix prices

Import `DinghyVerified`, namespace `LangtonsAnt.Pigment.Dinghy`.
All boards start at (-1,1) facing west, and all edits below are
made **initially**. Times use zero-based read indices: observing
n reads means observing 0 through n−1.

* `source` has exactly the three black sites (0,1), (1,1), (1,-1).
  Its first visits to those sites are 3, 4 and 28. Its initial
  origin-centered sup radius is 1. At t=112 it reaches height
  x+y=6 for the first time, entering (5,1) from (4,1). At this
  record the original SLUICE counts q(2),q(3),q(4) are 3,1,2.
  Both older tests INLET and SILL fail, while SKIFF applies.
* `middle` adds (5,3); `edited` adds (2,6) to that. Consecutive
  read streams first disagree precisely at 132 and 222 respectively.
  In each comparison the earlier board reads white and the new one
  black. The two added marks in `edited` are first queried at 132
  and 222. Composition with SKIFF gives `Dock.Extension` for
  N=132 and R=3, diagonal lag 104 from 367, and the project standard
  anchor at 469. Neither time is claimed earliest.
* `Schedule.cost` computes the price of **every** prefix from the
  list of first contacts, not just of these boards. Here the price
  is the number of listed contact indices strictly below n. The
  three, four and five marks give the exact whole-read-stream
  minimums, even among realizations with different initial poses.
  The coverage deadlines are respectively 29, 133 and 223 reads.
* `recover`: the entire edited read sequence is forced among all
  starts with at most five initial marks exactly when n≥223.
  `fixed_count` and `fixed_pose` give the same threshold at exact
  count, and at exact count with known pose. `anchored` gives the
  same threshold for forcing **the specified** clock (367,104)
  at exact count and known pose, not for unrestricted eventual
  standardness.
* `spare` replaces only (2,6) with (-1,6), a point never queried
  on `edited` by `shadow`. These two boards have identical pose,
  five distinct marks, sup radius 6, and the same tight rectangle
  [-1,5] × [-1,6] for **initial ink plus initial head** (not
  necessarily ink alone). Their reads agree for 222 observations;
  the next is black on `edited`, white on `spare`. Thus even
  knowing that the board is one of these exact two gives a sharp
  223-read threshold (`binary`). `known_box` states the
  corresponding initial-state identification result for `Box`,
  which also includes the two shared side witnesses (5,3),(1,-1).
  No long-term claim is made about the other boards.

## Replay

Lean 4.36.0, no Mathlib. Supply prebuilt `SkiffCofinal`,
`MeltTest`, `MeltCost`, `LedgerChoice` and their transitive
dependencies on `prior_olean_paths`. Build the nine files in
manifest order. The only new trajectory reduction is
`DinghySample.sample` by `decide +kernel`, through time 112 on
`source`. All edited, spare and intermediate conclusions are
symbolic; the previously checked SKIFF receiver is reused.
All 42 axiom reports are ordinary.

```bash
set -euo pipefail
sha256sum -c DINGHY.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < DINGHY.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 42
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
