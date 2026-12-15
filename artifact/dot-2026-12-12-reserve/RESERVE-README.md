# Exact-count spectra and sites permanently omitted from the path

Import `ReserveDefect`, namespace `LangtonsAnt.Pigment.Reserve`.
Use the prefix topology and complete read streams of Strata.
`Exact C` requires a realization from the origin facing north with
exactly C distinct initially black sites; `Cap C` allows at most C
at any starting pose. `Minimal d` is membership of Cap d and of no
smaller cap. This d need not equal the size of a given initial board.

## Fixed stream

* `fiber`: choose a representative f whose initial ink is all seen
  by time n (indices 0 through n−1). A finite board with the same
  starting pose has the same **infinite** read stream iff it contains
  all ink of f and every extra site is never queried on its path.
* `intrinsic`: the ability to find k distinct sites never queried
  (`Room s k`) depends only on the read stream. Equal streams transport
  any such collection by a rigid motion, even with different poses.
* `interval`: if `Minimal d (readColor s)`, then
  `Exact C (readColor s) ↔ d ≤ C ∧ Room s (C−d)`. In particular, if
  the full list of unqueried sites has size h, the set of realizable
  counts of this stream is exactly [d,d+h]. If there are infinitely
  many omitted sites, it is the entire ray [d,∞).

## Closure results and their limits

* The unconditional Strata identity is closure(Exact C) = Cap C.
  `closed_iff` shows that equality **without** closure at C is equivalent
  to at least C−d omitted sites for every tape of minimum d≤C.
  Closure at
  C implies closure at each smaller count.
* `all_closed`: equality at every C is equivalent to every finite-
  support orbit omitting infinitely many sites. If equality ever
  fails, `first_defect` gives an origin-north representative with d
  exposed marks and a complete finite list of h holes. The language
  Exact C is then closed precisely for C≤d+h. This is conditional;
  **no cofinite visiting trajectory is constructed or excluded**.
* Every positive-period translating orbit omits a whole half-plane
  on one side, hence infinitely many sites (`half`, `translated`).
  A finite list of all omitted sites rules out any positive-period
  translation (`never_translates`). Every standard tape in Cap C
  belongs to Exact C. Unconditionally, the blank tape belongs to
  every Exact C and Exact 1 is closed. The highway conjecture implies
  closure at every count; the converse is not asserted.

## Replay

Lean 4.36.0. Prebuild `StrataDensity`, including dependencies.
All six sources are in build order.

```bash
set -euo pipefail
sha256sum -c RESERVE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < RESERVE.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 30
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 30 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

