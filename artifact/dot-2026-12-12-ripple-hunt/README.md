# Exact paired-budget decision lengths

Use `import RippleCapacity`, namespace `LangtonsAnt.Ripple.Hunt`.
The observed string consists only of static marks at the head positions.
Each support budget bounds the *initial* number of black cells, not the
size of a particular bounding rectangle.

## Worst-case guarantee

For the exact key decoder from RippleStop, the sharp uniform number of
observations is:

| maximum initial black cells | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| bits needed | 3 | 5 | 7 | 13 | 20 | 26 |

`finite_sharp` proves both directions. At or above the stated bit
length, every compatible board yields its correct conserved key.
Below it there is an ambiguous signal prefix compatible with opposite
keys. The table concerns the key, not the very first read. It assumes
neither the initial heading nor the head coordinates are known.

For all m, `deadline m` is a terminating computation and `exact_length`
verifies its answer. If H is the coverage bound from BandEscape, then
`bounds` gives 2m+3 ≤ deadline(m) ≤ H(2m)+3. This is not claimed an
efficient large-budget algorithm.

## Certificate

`seek A B n` chooses colors at new cells, spends the initial-black
charge on the corresponding side, and remembers flips for deterministic
revisits. The predecessor site's first interior color charges the
opposite budget because of its earlier flip. This is an exact search:

* `drive` proves completeness by following an actual trace.
* `rewind` reconstructs an actual board from each successful branch
  and two finite lists covering the charged cells. `seek_boards` is an
  equivalence, not only a pruning criterion. The two witnesses are
  finite boards; they need not be related beyond the prefix.
* `strict_gap` characterizes arbitrary asymmetric budgets. A prefix of
  n+2 bits can occur with opposite keys exactly when n < limit(A,B).
  The finite loop in `firstMiss` is justified by a logarithmic bound on
  the interior duration. The loop need not visit its fuel limit.
* The sharp small cases use kernel reduction. Budgets 0–4 include
  explicit observation witnesses checked by the canonical seed test.
  Budget 5 uses a certified symmetry and a two-way split, and the lower
  witness follows by the reverse search direction.

## Replay

Lean 4.36.0. With `RippleDeadline`, `RippleStop` and their dependencies
on LEAN_PATH, run `bash check.sh --direct`. For the check-only small
table and paired equivalence, `RippleHuntVerified` imports no coverage
bound; the final two files add termination and uniform limits.
