# MELT: an actual one-mark launch, nine to ten

Import `MeltThreshold`, namespace `LangtonsAnt.Pigment.Melt`.
This is one finite example. It proves neither cofinality for the
chosen start nor a general one-mark theorem.

## The two inputs

Both start at (4,−3), heading south. The nine original black points
are (1,2), (1,3), (2,−1), (2,0), (2,2), (3,4), (4,−3), (4,−2),
(4,3). The edited board appends (8,4) **at the start**. Time t
means immediately before the zero-based read at t.

`MeltSample` checks the original run: all positions before t=147
have x+y < 12, the last is (7,4), and at t the position is (8,4).
The chart has identity rotation, H=12 and initial radius 4, so even
the stronger margin H>2·4+3 holds. The INLET witness at 91 is (6,4).
All 19 LUMEN receipt colors are checked against the unedited state
at t=147. All nine initial marks have been queried in the first
108 reads.

`MeltVerified` transfers the verified LUMEN launch. The edited tape
first differs at 147 (white becomes black), the first query of
the tenth mark. At 394 it is at (13,6) facing north with a translating
104-clock; 496 is a standard anchor. These need not be earliest.
No asymptotic property of the unedited tape is required or asserted.

## Prices and identification

Both 147-read prefixes cost exactly nine; the edited 148-read prefix
costs ten. The whole tapes have minimum costs nine and ten even when
the initial pose may vary. The generic theorem
`LangtonsAnt.Pigment.Melt.prices` needs only a
high record, a duplicate-free input, and coverage of the old ink
before the record, not the template receipt.

For the edited board, 148 reads are necessary and sufficient for the
entire future to be determined under cap ten. The same sharp threshold
holds with **exactly** ten distinct marks, even if the starting pose
is supplied. Under this exact-count, supplied-pose promise, 148 also
characterizes when all matching inputs have the particular 104-clock
from 394. This is not a negative test for eventual standardness.

## Replay

Lean 4.36.0. Prebuild `LumenVerified` and `LedgerChoice` with their
transitive dependencies (including `LumenLift`). Five sources are
in manifest order. The 147-step witness uses `decide +kernel`. All
25 axiom reports use only ordinary axioms. No width-fourteen table.

```bash
set -euo pipefail
sha256sum -c MELT.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < MELT.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 25
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
