# Quiet-transition read dictionaries for black-cache accounting

Import `SluiceLexicon` and open `LangtonsAnt.BlackCountBound.Sluice`.
Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"`; supply absolute
compiled paths for `SuffixLexicon`, `TimeReversal`, `PowerVisits`
and their transitive imports. No dependency on the lag-alignment work.
The fresh build compares all public theorem axiom reports against
`axioms.txt`. Check the source manifest via `sha256sum -c SHA256SUMS.txt`.

## Claims

For any board and a ≥ W > 0, write L(W) = `Lexicon.count W` for
the exact number of physically realizable length-W read words.
For n transitions at times [a,a+n), M and E are the **black**
miss and eviction counts of the width-W recent-site history.

* `formula`, `event_bound`: D(W) = 1 + (3L(W) − L(W+1))/2
  is a positive integer and floor(n/D(W)) ≤ M+E. The quotient by
  two in D is exact (`size`). This is a proved denominator, not a
  claim of optimality. It beats L(W) iff L(W+1) > L(W)+2 (`discount`).
* `deadline`: M+E=0 implies 2n+L(W+1) ≤ 3L(W).
* `tally`, `dictionary`: if a list contains every W-key before
  a transition charging neither event, its length d gives
  n+1 ≤ (M+E+1)(d+1), hence floor(n/(d+1)) ≤ M+E.
  `realized`, `least`, `local_bound` use the actual distinct quiet
  keys of this window, which may be empty. No fixed dictionary for
  all windows is required.
* `signed` retains the signed change of live-cache size. If the
  endpoint suffixes match and signed read growth vanishes,
  `balanced_repeat` bounds both 2M and 2E below by floor(n/D(W)).
  `finite`, `finite_prefix` give black population inequalities
  on finite-support boards with exact duplicate-free endpoint lists.

## Why keys can be omitted

The W-key at t records the queries of [t−W,t). For an edge, include
the actual current query at t as the (W+1)st read. If its first
read j=t−W is white and that site is never queried at any k with
j < k ≤ t, it is black just after t and has just aged out of the
history. `eviction` proves its membership in the actual eviction
list, rather than charging an abstract proxy. Reversal complements
all reads and starts via `reverseC` at the final query t, not t+1.

There are L(W+1)−L(W) open W-words (fresh next position), half
starting black by reflection and color complementation. Give each
such black-initial word its legal black child. Reverse-complement
the child and delete its last, now white, letter. The resulting
W-keys are distinct since that letter can be restored. At an
occurrence of such a key, a white continuation forces the eviction
above; a black continuation is a black miss because two distinct
legal continuations require a fresh position. Thus every such key
can be omitted from the quiet dictionary (`triggers`).

Across the n+1 snapshots a,…,a+n, stamp each key by the event
total strictly before its time within the window. Replace the key
by [] at the last snapshot and before any transition with an event.
Of two different equal-stamped snapshots, the earlier one must
be quiet and therefore retains its nonempty W-key. For two retained
keys use the event-free no-repeat theorem. This preserves injectivity
and explains the extra slot in D(W).
