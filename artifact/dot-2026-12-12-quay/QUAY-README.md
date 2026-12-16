# QUAY: which marks must escape?

Import `QuayReturn`, namespace `LangtonsAnt.Pigment.Quay`.
Fix a finite presentation f in **its given pose**, which need not
be normalized. Assume `Live f`: the initial list is duplicate-free
and every initially black site is eventually queried. Its size d
is then the minimum price for the complete read tape x, even when
competing poses are allowed. Let M = `Tide.crest x`, the least
standard-completion budget sufficient at every prefix.

## Exact decomposition for w > 0

For a **positive** integer w, M ≤ d+w iff there exists a list H
with `Split f w H` (`split`):

* The stationary list H has fewer than w distinct points. It is
  disjoint from the original marks and never queried by the
  original trajectory. Appending it alone gives the identical tape.
* For every prefix length N and radius R, append a further list of
  w−|H| new points, all outside the origin-centred closed Chebyshev
  ball of radius R. The pose and first N reads of f are preserved.
  All w additions are on the **initial** board, not online edits.
* The final list is duplicate-free and all active, including the
  stationary points, and its trace is standard with whole-tape
  minimum cost exactly d+w. The same H works at every N,R.

The proof maximizes the number of fixed extra sites that can be
required in all arbitrarily close active approximants. Every
further fixed point is excluded after a sufficiently long prefix,
hence so is every finite collection of such points. If all w were
fixed the resulting trace would still be x, contradicting exact
minimum d+w. No stabilization time is computed.

## One and two additions

`Direct f w` requests w active additions all beyond arbitrary R
and preserving every requested finite prefix, with a standard
result. `one` proves M ≤ d+1 iff `Direct f 1`. Thus the
one-overhead ambient derivative criterion of TIDE is equivalent
to direct single-mark extensions for **all** live f (`ambient`),
not merely for a convenient representative of each tape.

At w=2, either both points can escape, or one previously invisible
point can be fixed and the other escapes (`alternatives`, `two`).
The mixed case does **not** put both points at arbitrary distance.
For any split, one may also require that the first changed read
be outside the requested ball and that no stationary point be
queried until more than L further steps have elapsed, for any
given L (`Split.first`, `Split.returning`). In the mixed case that
requires an actual return from the far perturbation to the fixed point.

These are equivalences under the stated bounds on M. They do not
prove any universal one- or two-mark completion theorem. Inactive
old marks cannot silently be kept when using the live hypotheses.

## Replay

Lean 4.36.0. Prebuild `TideUniform` and `ReserveFiber` with
transitive dependencies. The seven files are in build order.
All 34 reports use only subsets of the three usual axioms.

```bash
set -euo pipefail
sha256sum -c QUAY.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < QUAY.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 34
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```
