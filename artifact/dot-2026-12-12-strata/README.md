# The exact Cantor–Bendixson ranks of color-stream languages

Import `StrataDensity`, namespace `LangtonsAnt.Pigment.Strata`.
The ambient space is **all infinite binary sequences**. A basic
neighborhood at x consists of streams matching x on indices 0 through
n−1, for any n. Closure, limit points and isolated points are defined
directly in this topology. A limit point must have a **different**
member in every neighborhood and need not be a member itself.

* `Cap C` consists of complete read streams from finite boards with
  at most C initially black sites, arbitrary pose. `Exact C` uses
  exactly C distinct sites with the pose fixed at (0,0), north.
* `by_prefix` and `closed`: a stream belongs to Cap C iff each finite
  prefix belongs to its Gloss dictionary at C. A single minimal
  prefix model attaining the maximum prefix price realizes the
  entire stream. Its existence gives no deadline for finding it.
* `exact_closure`: the closure of Exact C is Cap C. This **does not**
  assert equality of those two languages of infinite streams.
* `derivative`, `exact_derivative`: the ambient limit points of either
  Cap (C+1) or Exact (C+1) are precisely Cap C. Cap 0 is the singleton
  blank stream; its derivative is empty. Consequently the C-th
  derivative of Cap C is nonempty, the (C+1)-st empty (`height`).
* A stream requiring a minimum of d initial black sites has zero-based
  rank C−d in Cap C (`rank`). Inside a cylinder with a realizable
  prefix of minimum price d, the last nonempty derivative is also
  numbered C−d (`cylinder_height`). Every legal cylinder contains
  isolated streams whose minimum price is exactly C (`neighboring`).

## Equivalences, not a proof of density

`isolated_reduction`, `density_iff`, `minimal_density_iff` and
`exact_density_iff` characterize the full highway conjecture.
It is equivalent to standard streams being dense **within each cap**,
and remains equivalent if the approximating standard streams must
have minimum cost exactly C or admit exact count C. Every finite
stream realization has a least budget. At that budget its stream is
isolated, so density there forces the stream itself to be standard.
The converse uses either the original stream or the proven density
of full-cost streams. These are **reductions only**; no standard-stream
density assumption is discharged.

## Replay

Lean 4.36.0. Prebuild `GlossDictionary` and `EntranceChecker`,
including dependencies. All five sources are in build order.

```bash
set -euo pipefail
sha256sum -c STRATA.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < STRATA.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 28
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 28 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

