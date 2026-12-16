# LUMEN: a one-mark launch with a rear receipt

Import `LumenVerified`, namespace `LangtonsAnt.Pigment.Lumen`.
These results use a local trigger on the original trajectory. They
do **not** assert that it occurs for every finite initial board, or
that it occurs cofinally even on a particular one.

## Record, receipt and effect

Use a quarter-turn chart `Buoy.place r o`, H = `Bight.level r o`.
Let f be the original finite initial state. Assume
`High f t r o`: H > 2·Palette.radius(f)+2, all earlier positions are
strictly in x+y<0, the position at t−1 is (−1,0) and at t is (0,0)
in this chart. The added mark is **o on the initial board**, keeping
the same initial pose. It is new and active. All reads strictly
before t agree; at t white becomes black.

`Ready` specifies the following 19 local colors on the **original**
board at instant t, before reading the origin:

* Black: (−5,0), (−5,1), (−4,−1), (−3,−1), (−3,0), (−2,−1),
  (−2,0), (−1,0).
* White: (−4,0), (−4,1), (−4,2), (−4,3), (−3,1), (−3,2), (−2,−2),
  (−2,1), (−1,−2), (−1,−1), (0,−1).

`launch`: under this receipt and High, the edited orbit reaches
local (5,2) facing north at t+247; it translates with lag 104 from
then, with a standard anchor at t+349. Neither instant is claimed
earliest. This gives `Dock.Extension` for N ≤ t, 2R < H.

## Exactness and reduction

`same_iff` and `short_iff`: at a High record the receipt is equivalent
both to the entire edited launch tape matching `starter` and to matching
its first **53** reads (relative indices 0 through 52). This tests the
specific tape, not general highway formation. Every listed rear site is
actually queried: 18 before relative time 53 and (0,−1) at 57. The
finite check accounts for every read before step 247; from the latch
onward all positions satisfy x+y ≥ 4 by the protected seed proof.

Six bits are automatic at a High record: INLET's white (0,−1),(−1,−1)
and black (−1,0), plus white (−4,3),(−3,2),(−2,1) in the first lane.
INLET's `Seen` witness (a position (−2,0) at i with i+4<t) supplies
exactly the needed black pair (−2,0),(−2,−1), given the other
automatic INLET bits. With **one extra unit of clearance**,
H > 2·Palette.radius(f)+3, whiteness at (−4,2) and (−3,1) forces
(−4,1) white as well: the two upper neighbors were never visited,
and the first hypothetical visit to the gap would require one of them.
Thus `path_iff` replaces the receipt by `Seen` and ten tests `Extras`
(the first five black sites, and white (−4,0),(−4,2),(−3,1),(−2,−2),
(−1,−2)). No minimal test count is claimed.

## Cofinality is an assumption

`repeat_iff` equates cofinal records with these reduced tests to
cofinal records with the full receipt. `Repeated.direct` then yields
`Quay.Direct f 1`, i.e. one active added mark at arbitrarily large
distance preserving any given read prefix. With `Quay.Live f`, this
bounds the standard-completion budget by the original price plus one.
Conversely if direct one-mark extension fails, `obstructed` says that
at every sufficiently high record with Seen the ten tests cannot
all hold.

## Replay

Lean 4.36.0. Prebuild `KeelLift`, `InletCofinal`, and `InletReceipt`
with their transitive dependencies. The nine files are in manifest
order. The numerical latch/contact proof uses `decide +kernel`.
All 36 audit reports use only ordinary axioms. No width-fourteen table.

```bash
set -euo pipefail
sha256sum -c LUMEN.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < LUMEN.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 36
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
