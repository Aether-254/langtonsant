# JIB: an exact 24-step gap has two possible footprints

Import `JibNext`; namespace `LangtonsAnt.Pigment.Jib`.
A span fixes a finite f, a quarter-turn chart r and two first
east records t,u in that chart. Their signed coordinate sums
differ by +2, the first strictly above 2·radius(f)+3, where
the initial sup radius includes the head. Take u=t+24.
The unedited profile qᵢ counts visits before t at relative
position (−i,i−3) of the first record.

## Displacement and vacancy

`displacement`, `hits`, `vacancy` give the following exhaustive
alternatives. Displacements are in chart r, but the sites
Aᵢ=(−i,i−2) are **relative to the second record**. The A-support
counts visits at times strictly before u−2 (the final pivot).

* q₂=2: displacement (−2,4), A-support {1,−2}, SILL vacant.
* q₂=3: necessarily q₃=2, displacement (0,2), A-support {1,0},
  SILL not vacant.

The mod-four clock forces the q₂=2 pivot's early visit at
index 14 after a climbing detour. In the long sweep it is at
index 6 instead. Both cases have a saturated return approach.
The classification is necessary; no realization or frequency
of either case is asserted. A local vacancy test is not by
itself a claim of arbitrarily distant edits.

## Receipt and following gap

`footprint` at k=24 gives new q₂=3 and all new qᵢ=0 for
i≥3. `all` combines this with MAST for all k≤24. In particular
the resulting three-count condition `Bare` holds (`bare`).
`thirty` needs only that condition at a high record to force
a subsequent gap of at least 30. Thus `next` gives v−u≥30 and
`isolated` excludes consecutive 24s, assuming a next first
east record v two levels higher in the same chart. No
existence of a later record or SILL exclusion is assumed.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `SparMiddle`, `MastWindow`,
`SparReceipt` and their transitive imports. Ten source files
in manifest order, 24 strict reports on ordinary axioms.

```bash
set -euo pipefail
sha256sum -c JIB.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < JIB.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 24
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
