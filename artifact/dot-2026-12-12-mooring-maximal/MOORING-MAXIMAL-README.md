# MOORING: the strongest open-gap accounting is unique

This comparison holds for a **fixed** board s, query horizon N and
projected interval of length r starting at the initial head. The head
need not reach the far end just to compare the splits. If it reaches
that far by time N, the physical bound of MOORING-PHYSICAL applies to
the winning split.

Consider all lists ds of positive stretches summing to r. A split is
valid (`Chain`) if no strictly interior column **inside any one stretch**
contains an initially black site queried at a time t < N. An active
column may be a shared endpoint. Besides the mandatory active interior
cuts, a competing split can insert as many additional inactive cuts as
it likes. Each stretch of length k earns the familiar lower bound
`fee k = FreshPieces.due k + 4(k−13)₊`.

The maximum sum of fees is exactly `invoice s N r`. The unique
maximizing list is `gaps s N r`, the canonical split from the actual
active columns. In particular:

* `Chain.active_knots`: every active interior cut is mandatory;
  `extras` lists exactly the inactive cuts of ds.
* `Chain.penalty`: writing m for the number of extra cuts,

      m ≤ invoice − sum of the competing fees ≤ 80 m.

* `Chain.best_iff` and `Chain.canonical_iff`: no gratuitous cut iff
  maximum accounting iff the canonical ordered length list.
* `join_examples`: joining 1+1 gains 1 and joining 13+13 gains 80,
  so both one-join constants are sharp for the arithmetic comparison.

This maximizes an accounting rule with fixed active projections, not
motion of an ant. It does not contradict MOORING's minimum under a
different constraint (fixed number of stretches, positions free).
For r=0 the only split is empty. For r>0 positive lengths are mandatory.
Import `MooringPenalties`, namespace `LangtonsAnt.Foreland.Mooring`.
No job data are evaluated.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `MooringLedger` and their transitive imports on LEAN_PATH. Compile all 6 modules in manifest order. All 27 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c MOORING-MAXIMAL.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < MOORING-MAXIMAL.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 27
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
