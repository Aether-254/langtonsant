# FIN: finite-time diagonal speed from a first record

Import `FinFront`; namespace `LangtonsAnt.Pigment.FinReach`.
For a finite input f, choose a **fixed** quarter-turn chart r.
Write Lᵢ for the signed sum X+Y in this chart at time i. The
radius is the initial sup radius about the origin including the head.

## From one record to any later endpoint

`bound` assumes `Tack.High f t r o`: at t the first arrival at
level Lₜ is eastward in the chosen chart, with Lₜ>2·radius(f)+3.
For every v≥t,

    19·(Lᵥ−Lₜ) ≤ 2·(v−t)+18.

The endpoint v can be any time. It need not be a record, nor
have a prescribed direction or parity. Unboundedness is unnecessary.
`conditional` states that if Quay.Direct f 2 fails, there is one
finite threshold K above which every such record in every chart
obeys 22·(Lᵥ−Lₜ) ≤ 2·(v−t)+4.

`through` constructs the entire consecutive first-record train from
a single aligned reach. At the first arrival above all previous
levels at the opposite parity, the arrival direction is north and
the cell is fresh white. Therefore the next step is east to the
next aligned level. This one step costs 2 on the doubled time scale
and gains c≥2 on the left, preserving the endpoint correction.

## Empty-frontier version

`frontier` takes a SKATE rule (threshold K, rate c≥2, allowance d).
For any integer H>K, if **every** i<t has Lᵢ<H, then for all v≥t

    c·(Lᵥ−H) ≤ 2·(v−t)+2d+e,

where e=0 for an aligned H and e=c−2 otherwise. Here aligned
means (H+1)%2 equals axisParity of the initial state rotated into
the chart. The unaligned surcharge reflects that a first H+1
arrival is no earlier than t+1. This uses genuine prior history
and a threshold above all initial ink, not just an empty local box.
SKATE supplies (K,c,d)=(2·radius(f)+3,19,9) unconditionally
and (K,22,2) above a common threshold under the stated obstruction.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `SkateBounds` and transitive imports.
Four files in manifest order, fourteen audits, ordinary axioms only.

```bash
set -euo pipefail
sha256sum -c FIN.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < FIN.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 14
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
