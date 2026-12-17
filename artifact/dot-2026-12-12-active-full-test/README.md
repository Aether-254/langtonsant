# Two finite certificates for saturation

For cap k, a snapshot qualifies when at most k **currently**
black sites are queried at that time or later. Saturation means
the optimum uniform rate of qualifying snapshots is 1. Work is
in `LangtonsAnt.Bilateral.Active.FullTest`.

* `blocked k n` builds one finite board per n-bit word. On each
  board it checks the n lags j=0,…,n−1, using the ink present
  **at j** and queried during [j,n). Thus the last lag has a
  single read, with no extra read at n. The result is true if
  **no** board passes at every lag. For n=0 it is false.
* `all_starts`, `finite`: this finite computation answers the
  same question for arbitrary boards (including infinite
  backgrounds) at arbitrary start times b, using [b+j,b+n),
  or just for all finite boards at time 0. Every genuine prefix
  has a representative by `Trace.catalog`, and `Sight.same_test`
  preserves the tests. Even for an impossible bit string the
  candidate tested is a genuine board, not the string.
* `permit k w` checks a nonempty immediate translating word whose
  entire period qualifies. The canonical finite seed works
  forever (`actual`). Primitivity is not required.
* `closed`, `above`, `split`: a blocking n exists exactly below
  the first saturated cap; a permitting word exists exactly at
  or above it. These are mutually exclusive, with no assumption
  of positive optimum. A failed individual test is not a verdict.

The results prove correctness and completeness symbolically.
No search is evaluated and no numerical threshold is asserted.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveWitness`, `ActiveSight` and their dependencies. Both
modules are rebuilt and all 17 theorem axiom reports compared
exactly.
