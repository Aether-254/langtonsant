# SILL: the exact launch-line test for reusing the pivot

Namespace `LangtonsAnt.Pigment.Sill`. At an INLET record of height
H > 2·radius+2 and time t, use the local coordinates of that record.
At T=t−2 the ant is at (−1,−1) facing east, about to read black.
Call this position the pivot. Before T its diagonal has been reached,
but the strictly forward half-plane of the pivot has never been entered.

## Which cells matter?

`exact_boundary` identifies the entire set of sites (x,−x) queried
by KITE on its launch line:
**x ≤ −4, or x = −2, 0, 1**. The terminal live strip accounts for
exactly x ≤ −5. The first 290 reads are checked separately by
`SillData`, including x=1 at step 6, x=−2 at 60 and x=−4 at 144.

Install two initial marks at (1,0) and (1,2) *relative to the pivot*
(i.e. (0,−1) and (0,1) in the record chart). `exact_pivot` says
the edited read stream starting at T equals KITE's **if and only if**
no pre-T position had the form (x−1,−x−1) for
**x ≤ −4 or x = −2 or x = 1**. This is `Vacant`. Every earlier
departure at that level read white; the resulting ink records
each such visit. Other ink on the line can be ignored.

`immediate` gives `Dock.Extension` for N ≤ T and 2R ≤ H−2.
The edited head queries the marks at T+3 and T+39 and has the
translating clock from T+290 and the standard anchor at T+392.
This method only promises to preserve reads at indices < T,
not the entire prefix before the old record t.

## Combined obstruction

`options` accepts the INLET position witness or the clean pivot.
For a fixed finite initial state, if such records occur at unbounded
heights, `Frequent.direct` gives direct two-mark completion for every
finite prefix and distance bound. `Frequent.crest` additionally assumes
`Quay.Live`. Conversely, if direct two-mark completion fails,
`obstruction` forces both a previous dangerous-line query and the
INLET t−4 exclusion at every sufficiently high record.

No cofinality is assumed in the local equivalence or proved globally.
Failure of the exact KITE test does not rule out eventual standardness
via other paths. This is not a universal +2 theorem.

## Replay

Lean 4.36.0. Prebuild `BightLoop`, `BightTrigger` and `InletCofinal`
with their transitive dependencies. Six sources in manifest order;
31 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No width-fourteen table is used.

```bash
set -euo pipefail
sha256sum -c SILL.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < SILL.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 31
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
