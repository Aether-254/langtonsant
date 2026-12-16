# YOKE: a common 32-update wait after every short diagonal gap

Import `YokeBound`; namespace `LangtonsAnt.Pigment.Yoke`.
Use a finite f and a fixed quarter-turn chart r. A high first
east record means the first hit of its chart coordinate sum H,
heading east, with H>2·radius(f)+3 (initial sup radius including
the head). A span ends at the first east record two levels higher.

* `bound` at a single high first east record u with `Jib.Bare`
  (q₂=3, q₃=q₄=0) forces the next span to end at v≥u+32.
  Here qᵢ counts visits before u at relative (−i,i−3).
* `next` gets that receipt automatically from a preceding span
  t,u with u≤t+24. No SILL or edit assumption.
* `pair` gives t+52≤v if u<t+26 and u−t is neither 10 nor 18.

All conclusions concern first records that exist in the same
chart; no frequency, attainment or future existence is asserted.
JIB rules out gaps below 30. A putative 30-gap needs a repeated
pivot at step 28. A forced descent at 21 or 23 precludes the
western perch's black approach, and two whites preclude the
origin's horizontally saturated return. The middle perch is
excluded by the mod-four clock.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `JibNext` with transitive
imports. Four source files in manifest order, ten strict reports
using ordinary axioms.

```bash
set -euo pipefail
sha256sum -c YOKE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < YOKE.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 10
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
