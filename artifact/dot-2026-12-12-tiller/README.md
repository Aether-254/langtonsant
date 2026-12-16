# TILLER: a four-count opening or seven nearby visits

Import `TillerSummary`, namespace `LangtonsAnt.Pigment.Tiller`.
Use an original finite state f with first diagonal record
`Inlet.Record f.toState t r o` and H = `Bight.level r o` strictly
greater than twice its origin-centered sup radius plus three.
The incoming direction at the record is east in the chosen chart.
Let q(i) count visits strictly **before** t at local (−i,i−3).

## Finite alternatives

`Pass q` depends solely on q(1),q(2),q(3),q(4). The three disjuncts
are equivalent, on this record, to the INLET position test, HARBOR's
two vacant positions and SKIFF's prescribed infinite receiver,
respectively:

1. q(2)=5.
2. q(1)≤2 and either [q(2)≠3 and q(3)≤2] or q(3)=0.
3. q(2)=3, q(3)=1 and q(4)≤2.

This includes the earlier INLET/SILL/SKIFF combined test without
requiring vacancy on a distant ray. Under any disjunct, `options`
produces an explicit two-new-mark `Dock.Extension` for N≤t+1 and
2R+2≤H. The pair depends on which disjunct is used.

## Local rejection and global necessity

`blocked` identifies failure of these **specific local** tests
exactly as one of the following:

* q(2)=2 and [q(1)≥3 or q(3)≥3]; or
* q(2)=3 and [(q(3)=0 and q(1)≥3), or (q(3)=1 and q(4)≥3),
  or q(3)=2].

`must_pay` then forces at least seven visits within **one** window:
either q(0)+q(1)+q(2)+q(3)≥7 or q(1)+q(2)+q(3)+q(4)≥7.
The trigger uses four counts; its fee may use a fifth count q(0).
These are visits including repeats, not seven distinct positions.

`Frequent.direct` and `sparse` give sufficient cofinal conditions
for `Quay.Direct f 2`. With the extra all-active duplicate-free
assumption, `Frequent.crest` gives the corresponding closure bound.
`failure` shows that nonexistence of arbitrary-distance two-mark
extensions would force the obstruction at **every sufficiently high
record**, not conversely. No assumption of cofinal openings is
discharged, and no nonstandard orbit is claimed.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `HarborVerified` and
`SkiffCofinal` with transitive dependencies. Three files in manifest
order. This packet has no new numerical replay. Fifteen reports:
one axiom-free and fourteen using subsets of the usual three.

```bash
set -euo pipefail
sha256sum -c TILLER.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < TILLER.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 15
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
