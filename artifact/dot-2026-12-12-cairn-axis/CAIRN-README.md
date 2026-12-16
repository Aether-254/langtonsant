# CAIRN: all-level obstruction and the two-cell axial implication

Namespace `LangtonsAnt.Pigment.Cairn`. The constructions use the
**original** starting pose and two new initially black sites, not
interventions during the run. No axial example is asserted.

## At least one full side, not just a subsequence

`unbounded` chooses a single quarter-turn r with unbounded projection
H = x+y in the rotated frame (on any initial board). For every such r,
`Unbounded.record` supplies a first east-facing arrival at each height
H = 2n+c for n larger than the sup norm of the starting position,
where c = 1 − axisParity of the rotated initial state. The parity and
rotation are fixed for all n. Record times increase with H.

For finite initial f, suppose direct two-mark extension fails, meaning
`¬Quay.Direct f 2`. On every such side and **every sufficiently high**
eligible level, `Unbounded.paid` gives the following toll at the record
time t, in coordinates centered on the record:

* At T=t−2 the pivot (−1,−1) receives its second visit. There was
  exactly one occurrence at an index less than T.
* A distinct site (x−1,−x−1) for x ≤ −4 or x = −2 or x = 1
  had exactly one occurrence before T.
* An earlier occurrence of (−2,0) could only be at t−4.

`ladder` obtains one such side; `segment` places both earlier visits
between the previous record (inclusive) and T (exclusive). The
visits paid on different increments do not overlap.

## Two-cell axial translation

Fresh east arrivals force the next two moves south and west. Thus the
next record two levels higher cannot occur until at least six updates
later. If the increment is exactly (2,0) in this chart, the previous
record supplies the strict INLET witness. Failure of direct two-mark
extension eventually forbids this increment (`forbidden`).

`axis`: for any finite f with a positive-period `HighwayFrom` tail
whose drift is (±2,0) or (0,±2), **`Quay.Direct f 2` holds**. That is,
for every N,R, one can add two distinct active marks beyond radius R,
preserve the first N reads, and obtain an eventually standard orbit.
`axis_crest` additionally assumes `Quay.Live f` for a bound on the
completion threshold. The proof only needs position translation
(`Shift.direct`). For onset U, lag P and cutoff
2·(norm of starting position + U + P), the first-passage argument
clears the entire pre-onset segment and one shifted lag before
pulling a candidate earlier hit back by P. `Shift.axis_all` even
identifies the witness at time t−P for every high enough record
(taken above cutoff+2 and 2·radius+4).

This does not establish existence of any such tail or prove the
unedited trajectory standard, and does not bound arbitrary
non-translating orbits by two additions.

## Replay

Lean 4.36.0. Prebuild `KiteDiamond`, `BightChart`, `InletBridge` and
`SillUnion` with transitive dependencies. Seven sources in manifest
order. Of 35 reports, `rotate` uses no axioms; the rest use only
subsets of `propext`, `Classical.choice`, `Quot.sound`.
No width-fourteen table or new finite search is used.

```bash
set -euo pipefail
sha256sum -c CAIRN.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < CAIRN.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 35
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
