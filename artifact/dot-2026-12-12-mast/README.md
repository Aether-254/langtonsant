# MAST: the 22-step diagonal gap forces a clear SILL

Import `MastWindow`, namespace `LangtonsAnt.Pigment.Mast`.
Fix a single quarter-turn chart r in each passage. Supply
`Tack.Span f r t u o p`: for a finite input f, the original
first arrivals at levels H and H+2 are eastward, at (t,o) and
(u,p). H > 2·radius(f)+3; radius includes the head.

## Main statements

* At **gap 22**, every query of the new Aᵢ=(−i,i−2) before the
  new pivot time u−2 has i=1 or −1 (`marked`). In particular,
  `footprint` gives the new q₂=3, qᵢ=0 for all i≥3 and SILL
  vacancy. Here qᵢ counts visits strictly before u to the new
  Qᵢ=(−i,i−3); the observations concern the unedited orbit.
* For **all gaps below 24**, `frontier` gives the same histogram
  conclusions and SILL vacancy iff the gap is not 20. `delay`
  excludes every visit at or above H+4 at times u through u+27;
  `next` gives v≥u+28 if a third qualifying record exists.
* `cofinal` proves Quay.Direct f 2 if gaps below 24 other than
  20 occur at arbitrarily high such records. Charts may vary
  across witnesses, not within a passage. `obstruction` gives the
  corresponding uniform threshold under failure of Direct f 2.
  Local test failure does not imply global impossibility.

## Timing and geometry

`clock` uses twice x minus the horizontal-heading bit. A vertical
move increases this clock by one, an east move by one and a west
move by −3. Axis parity fixes the bit at equal positions. Thus
any two visits to one position are congruent mod four (`equal`).
A four-step return is not generally excluded. For the specific
fresh pivot of WAKE, every earlier visit satisfies WAKE's return
bound of six updates to the second visit, hence at least eight
(`every`). This gives ten updates to the subsequent record.

In the gap-22 case the new pivot at local time 20 therefore has
an earlier visit by index 12. The western and side retreats leave
only the origin as possible pivot; the deep retreat forces (−2,2)
at indices 12 and 20. In either situation the cell immediately
west of the pivot is white just before read 19, forcing a north
arrival there. Horizontal travel and the opposite vertical bound
then exclude all late contacts on the initial diagonal. The
theorems assert restrictions on actual cases, not their existence.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `RudderNext` with transitive imports
(including `WakeBelow`, `WakeRoster` and `RudderBranch`). Ten files
in manifest order, 29 strict reports, ordinary axioms only.

```bash
set -euo pipefail
sha256sum -c MAST.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < MAST.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 29
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
