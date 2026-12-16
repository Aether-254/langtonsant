# SKIFF: a third two-mark receiver at first diagonal records

Import `SkiffCofinal`, namespace `LangtonsAnt.Pigment.Skiff`.
The original finite state `f` has a first record at time `t`, position
`o`, in the quarter-turn chart `r`: all earlier heights are strictly
below `H = Bight.level r o`, with predecessor at local (-1,0) and
eastward arrival. Require `2*Palette.radius f + 3 < H`, where the
radius includes the initial head and initial ink in the origin-centered
sup norm. Local height at (x,y) is H+x+y.

Let q(i) count the **original** visits to local (-i,i-3) strictly
before t. Test `Need q`: q(2)=3, q(3)=1, q(4)≤2. These tests imply
both INLET and SILL fail (`High.separate`). Append the two initial
marks (0,2) and (-3,5) relative to the record, both at height H+2.
Do not change the initial pose or delete any original ink.

* `High.original`: the three tests are equivalent to the pre-read
  receipt in `SkiffBits.Rear` (four black, seven white). The edited
  front is fixed and the rear receipt is unchanged. `High.exact_window`
  and `High.exact_tape` give equivalent tests: the **edited** local
  read sequence starting at t matches the particular starter for
  54 reads (indices 0 through 53), or forever. Not a criterion for
  all possible standard launches, and no claim of a minimal horizon.
* `High.flight`: the first new contacts are t+20 and t+110. The
  original and edited read sequences first differ at t+20 (white
  vs black). The fixed replay reaches local (5,4) north after 255
  steps, and from then on every local query has x+y≥6. The edited
  orbit has a diagonal 104-step highway from t+255 and a project
  standard anchor t+357, not necessarily the earliest such times.
* `High.install`: for N≤t+20 and 2R<H+2 this is a
  `Dock.Extension f (edit f r o) N R 2`. Both marks are new,
  distinct, queried at or after N, and outside sup radius R.
* `Frequent.direct`: if arbitrarily high records on the original
  orbit pass INLET, SILL or SKIFF, then `Quay.Direct f 2` holds.
  With the additional `Quay.Live f` (duplicate-free, all initial
  marks active), `Frequent.crest` bounds the closure threshold.
  Conversely `failure` gives a **necessary** obstruction to global
  failure at all sufficiently high records: SLUICE's `Blocked`
  and q(2)=3 ∧ q(3)=1 ⇒ q(4)≥3. No cofinal occurrence theorem,
  unconditional +2 construction or nonstandard orbit is asserted.

## Replay

Lean 4.36.0, no Mathlib. Supply the prebuilt imports `SluiceSummary`,
`LumenHole`, `LumenShape` and their transitive dependencies on
`prior_olean_paths`. Build the eight source files in manifest order.
The sole new trajectory reduction is `SkiffData.checked` by
`decide +kernel`. No width-fourteen numerical table is needed.
All 41 printed axiom reports are ordinary.

```bash
set -euo pipefail
sha256sum -c SKIFF.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < SKIFF.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 41
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
