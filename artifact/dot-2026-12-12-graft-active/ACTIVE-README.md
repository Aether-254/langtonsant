# Every new mark is used: standard approximants of prescribed minimum cost

Import `GraftLevels`, namespace `LangtonsAnt.Pigment.Graft`. This
packet concerns the specific fourteen-site installation of GRAFT,
not the optimal cost of an arbitrary modification.

* At the first exit t from the prescribed square, the added sites,
  in `Seal.dots` order, have first query times t plus
  **1, 77, 76, 10, 74, 8, 9, 56, 73, 19, 55, 25, 52, 51**.
  The finite table checks the time and all earlier offsets for
  each site. `Installation.first` uses the footprint and the old
  prefix to rule out still earlier queries. If every old mark was
  queried before t, the entire new initial list is exhausted by M
  reads iff M ≥ t+78 (`Installation.exhaustion`).
* `active` preserves any specified finite read prefix and adds
  fourteen marks outside any prescribed finite origin-centred
  square. It assumes the original duplicate-free board starts at
  the origin facing north and has all its initial marks queried by
  some known time. The modified orbit is standard and its initial
  count is minimal among all realizations of the entire read stream.
* `any_price`: for any physical tape x, even from an infinite board,
  let p be the minimum finite cost of its first N reads. For **every**
  D ≥ p+14 a standard stream of minimum cost exactly D agrees on
  those N reads. `distinct_approximants` puts each stream of cost at
  most C in the derivative of the standard minimum-cost-D family,
  for all D ≥ C+14. This is not density at unchanged cost.

## Replay

Lean 4.36.0. Prebuild `SealTable`, `GraftRing` and `GraftWords`
including dependencies. The four sources are in build order.

```bash
set -euo pipefail
sha256sum -c ACTIVE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < ACTIVE.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 17
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 17 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.
