# Bit-backed graph and the exact 102-step detection horizon

With Lean 4.36.0, run `bash check.sh "$LEAN_PATH"` using an absolute
search path containing `FoldScale.olean` and its dependencies. This
builds eight modules from source, rejects warnings and compares all
axiom reports. The two numerical checks use `decide +kernel`.

All names below are in `LangtonsAnt.FreshPieces.Fold`.

## Executable graph

`Code.index` maps the entire integer lattice injectively to bit
positions. Its mask has no fixed bounding box. The exactness theorems
`Code.check_eq`, `Code.observe_eq`, and `Code.find_eq` equate the
bit-backed FIFO check, one-column observation, and early-rejection
graph traversal to the previous mathematical definitions. Being
unrestricted need not mean being cheap for very large coordinates.

## All positive translations at once

If two unrestricted tests succeed at the same input l, their computed
seeds and their exact horizons agree. `Code.find_all` shows that after
one successful traversal at horizon B, this same B detects **every**
positive translation of that synthesized seed, even with a later
starting time. `Complete.all_translations` gives the physical version
from the final arrival of any occurrence of a successful signature.

`primitive_generator` and `primitive_unique` establish existence and
uniqueness of the primitive period and displacement at each successful
list. `primitive_tests`, `primitive_translations`, and `primitive_find`
describe all successes, positive translations, and graph outputs as
positive powers, subject to the exact horizon in the graph case.

## Sharp witness

`Sample.early` is the nine-height list [4,0,0,2,4,4,8,2,4].
`Sample.late` is [0,2,4,4,6,4,2,4,2,2,6,4,6,8,6,2].
Both lists omit the implicit initial zero. The kernel verifies both
period-104 tests at displacement (2,2), their transitions into one
another, their rises 1 and 1, and their delays 2 and 102.

* `Sample.sharp`: both horizons are exactly 102, attaining the general
  bound P−2(m−1) at P=104 and m=2.
* `Sample.exact`: on either list the entire output relation is
  B ≥ 102 and n = 2k for a positive integer k, with displacement
  (2k,2k) and period 104k. Below 102 and at every odd length the
  graph returns no circuit.
* `Sample.translations`: the two synthesized seeds have just these
  positive translating periods and displacements, for every choice
  of the starting time.

This is a classification at the specified lists, not a claim about
all initial boards or the uniqueness of every period-104 word.
