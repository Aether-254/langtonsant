# Exact counting and fluctuation identities for read histories

Import `PrismCode`, namespace `LangtonsAnt.Pigment.Prism`.
Fix n observations, indices 0 through n−1. All sums below range over
`tree n`, **each compatible read word once**. This is precisely
`Gloss.dictionary n n`, representing all possible initial boards,
including infinite ones. Each word also has a finite realization.

For each word let r = `span` (number of distinct sites it queries)
and d = `dark` (number of those sites initially black). These numbers
are functions of the word alone. The executable `key` is the string
of initial colors in order of discovery. It has length r and d ones.
At fixed n the keys form a complete prefix-free code (`partition`,
`prefix_free`). Each infinite discovery input starts with precisely one
key, whose word is exactly its n-bit read history.

## Counting

* `kraft`: Σ 2^(n−r) = 2^n.
* `pascal`: Σ [d≤C] choose(n−r,C−d) = choose(n,C).
  A term with d>C is **zero**, not choose(n−r,0).
* `biased_count`: for nonnegative integers a,b and m≥n, put
  W = a^(r−d) b^d (a+b)^(m−r). Then Σ W = (a+b)^m.
  `fair_count` and `fixed_count` similarly allow m in place of n
  in the right-hand sides and unused-slot counts.

The unused slots are unconstrained **discovery bits**, not possible
placements of invisible marks on an infinite board. The proofs use a
local conservation law: an array F with F(r,d)=F(r+1,d)+F(r+1,d+1)
on the relevant triangle has Σ F(r,d)=F(0,0). Returning to a known
site contributes one forced child without changing either index.

## Exact moments

For m=n take a as white weight and b as black weight. The cleared
identities hold even at degenerate weights.

* `mean`: (a+b) Σ Wd = b Σ Wr.
* `fluctuation`: Σ W((a+b)d−br)² = ab Σ Wr.

For a=b=1 the centered square (2d−r)² thus has weighted mean
equal to the mean number **r of discoveries**, not the observation
count n. The weights reflect discovery input choices, not a uniform
sample over compatible read histories.

## Replay

Lean 4.36.0. Prebuild `ChronicleGate` and `TilesChoose`, including
dependencies. No `BandEscape` or `ChronicleHorizon` is needed.
All six sources are in build order.

```bash
set -euo pipefail
sha256sum -c PRISM.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < PRISM.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 29
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 29 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

