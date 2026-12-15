# Disjoint finite tests for the entire read-stream conjecture

Import `SlateVerified`, namespace `LangtonsAnt.Pigment.Slate`.
A stream is the complete sequence of read colors indexed from 0. Initial
board and pose are **not** part of its identity; in particular, several
boards may have one stream. Only finite initial black support is assumed.

* `layer n d` enumerates read prefixes of length n+1. The last position
  n is exactly where the minimum realization cost jumps from d to d+1
  for the last time. The rows are obtained from binary exception flags
  with a mandatory final true flag and d earlier true flags, decoded
  with the Scribe predictor and tested for legality. Thus the list is
  duplicate-free and has size at most binomial(n,d) (`unique`, `work`).
* Each surviving row xs represents the **infinite** stream of
  `Ledger.model xs`, a north-facing origin realization of minimal cost
  d+1. This is the unique possible continuation with cost at most d+1,
  not a claim of uniqueness for unrestricted continuations. `codes`,
  `split`, `no_duplicates` and `nonblank`: every nonblank finite-board
  stream occurs exactly once, across all layers. The blank-board stream
  is known standard and does not occur.
* `test fuel xs` runs the exact finite entry search through time fuel
  on that model. `batch n d fuel` checks all rows in this layer, and
  `level n fuel` checks all d from 0 through n at once.
  The executable predicate in the following equivalence is a finite
  Boolean computation at each numerical input:

  ```lean
  HighwayConjecture ↔ ∀ n, ∃ fuel, level n fuel = true
  ```

  `conjecture` and `batches` are equivalences only. No common effective
  bound on fuel and **no proof of the conjecture** is provided.
  `failure` characterizes its negation by one surviving finite row
  failing entry search at every fuel value, not by a single timeout.

## Replay

Lean 4.36.0. Prebuild `StrataDensity` and `TilesChoose`,
including dependencies. All five sources are in build order.

```bash
set -euo pipefail
sha256sum -c SLATE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < SLATE.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 24
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 24 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

