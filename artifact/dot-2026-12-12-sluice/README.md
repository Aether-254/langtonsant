# SLUICE: an exact third-row visit ledger

Import `SluiceSummary`, namespace `LangtonsAnt.Pigment.Sluice`.
The ledger is symbolic for arbitrary row length and record time;
it uses no fitted trajectory or new finite data replay.

## Coordinates and endpoints

In a quarter-turn chart centered at o, take an INLET record at
time t. Thus all previous positions have x+y<0, the position at
t−1 is (−1,0), and at t is (0,0), facing east. For a finite input f
use H = Bight.level r o > 2·Palette.radius(f)+3. The local `Fresh`
version only needs a start strictly below layer −3 and initially
white layers ≥−3, in addition to the indicated first east arrival.
Internally t = n+3, and a board at j means before read j.

For any integer i put Aᵢ=(−i,i−2) and Qᵢ=(−i,i−3). Let

* aᵢ be the number of Aᵢ visits **strictly before t−2**;
* qᵢ be the number of Qᵢ visits **strictly before t**;
* bᵢ be the 0/1 black bit of Qᵢ at t;
* dᵢ be 1 when i=2 and the heading at t−3 is south, and 0 otherwise.

## Identity and recovery

`Fresh.balance` gives, for every i,

    qᵢ + bᵢ + 4dᵢ = 2(aᵢ + aᵢ₋₁ + [i=2]).

The double charge dᵢ arises from a south arrival immediately followed
by an east departure. The first white read of that lower site would
have spent one of the same upper sites; their uniqueness leaves
only t−3 as a possible exception. Every aᵢ is zero or one, and a₁=1.
For i≠2, qᵢ≤4, with qᵢ=0 iff both adjacent upper counts vanish.
At i=2 there are exactly three cases:

* q₂=2 iff A₂ is queried at t−4;
* q₂=3 iff a₂=0;
* q₂=5 iff A₂ is queried at some j with j+4<t (INLET).

`row_sum` recovers adjacent a sums away from the center via
⌊(qᵢ+1)/2⌋. The known a₁ and recovered a₂ determine both directions.
`upper_eq` and `recover` show that equal Q histograms give identical
upper counts, colors of A at t−2, and colors of Q at t. Times and
boards may differ.

## Which triggers and which obstruction?

`profile` counts Q visits on the original trajectory. `exact_test`
identifies INLET with q₂=5 and SILL's clear pivot with

    q₁≤2  and  ((q₂≠3 and q₃≤2) or q₃=0)  and  qᵢ=0 for all i≥6.

`Open` is the disjunction of these two tests. `release` gives a
two-mark initial extension preserving N reads with both marks beyond
radius R when N+2≤t and 2R+2≤H.

If neither local test passes, `local_blocked` forces q₂∈{2,3} and
qᵢ≤4 everywhere. Moreover, some three to five distinct Q sites, all
queried, account for at least six visits (`Six`). A single local
failure says nothing about other extensions. `Frequent.direct`
requires open records at arbitrarily high levels. Conversely,
`failure` says that if the **orbit** has no direct two-mark
arbitrarily distant completion preserving arbitrary prefixes, every
sufficiently high record is blocked. The reverse implication is
not asserted.

## Replay

Lean 4.36.0. Prebuild `InletCofinal` and `SillUnion` with their
transitive dependencies. Ten source files in manifest order, all
56 reports using only ordinary axioms. No width-fourteen table.

```bash
set -euo pipefail
sha256sum -c SLUICE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < SLUICE.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 56
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
