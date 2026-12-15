# Positions only: the exact black-count and radius frontier

Import `Parallax104`, namespace `LangtonsAnt.Pigment.Parallax`.
The head starts at an arbitrary coordinate. Every initial black
site is at Chebyshev distance at most R from it, and there are
at most C black sites. Only positions are observed, starting at
time zero; in particular the incoming heading is unknown. The
target `Meter.Moving` requires both position and heading to
translate every 104 steps **from time zero**.

## Sharp classification of feasible bounds

`physical` proves that a finite position test exists exactly in
these cases:

* R ≤ 3: **all C**;
* R = 4: **C ≤ 16**;
* R = 5: **C ≤ 14**;
* R ≥ 6: **C ≤ 13**.

Whenever this is possible, the explicit function `test R n` works
for n ≥ `Pocket.budget R` moves, recorded as n+1 positions
(`physical_test`). This is an upper bound, not a claim that every
pair of bounds requires that many moves.

Outside those cases, even the full infinite path and the exact
initial black count do not suffice. `first_ambiguity` identifies
the least common cardinality of two indistinguishable starts:
17 at radius four, 15 at radius five, 14 from radius six on.
`least_pair` realizes the bound with opposite initial headings.
Both full poses translate after one step, so this is not a
counterexample to eventual translation.

## Why the test works

A first return to the start with its outgoing move observed gives
the missing color, as in `Compass104`. With no observed return and
R ≥ 4, guess white. In a canonical phase either the start is revisited
within 92 steps or the mandatory ink away from the origin plus one
meets the critical count. In the latter case a positive start cannot
have a black origin below that count. Nor can a negative black start
give a false positive by mimicking a white start: erasing the origin
and reversing the heading reproduces the sampled positions with one
less mark. The same lower bound applied to that white realization
excludes the mimic.

`ParallaxData` closes the phase comparisons and both additional
witnesses by `decide +kernel`. No numerical output is trusted.

## Replay

Lean 4.36.0. Prebuild `CompassData` and `Meter104` with all of
their dependencies. Only the final adapter imports `Meter104`.
Provide absolute dependency directories in `prior_olean_paths`.
The six sources are in build order in `PARALLAX.SHA256SUMS`.

```bash
set -euo pipefail
sha256sum -c PARALLAX.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < PARALLAX.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 28
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 28 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.
