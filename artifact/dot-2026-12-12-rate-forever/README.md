# Exact continuation and Hamming separation

Import `RibbonRobust`. The dynamical conclusions here are **conditional
on `Ribbon.Eight`** and an initial ink enclosure. This packet is analytical:
it does not prove that the finite eight-arc search succeeds.

* The record bits are the untagged historical-enclosure advances on
  departure ticks, not read colors. A successful short or long match
  from `RibbonWarm` forces every future bit in the tested phase.
  `Sample.forever` and `LongSample.forever` require no further waiting
  for the record enclosure to catch up. In the short version the
  historical extents and age in `ReadyAt` are essential premises.
* To see why the first translating block already works, there are
  exactly two record advances per axis in that block. All four arrivals
  point outward with drift component two. Each record therefore persists
  to the next period even before the general one-block persistence
  lemma applies. The eventual standard phase excludes any extra marks.
* `Perfect s a b c d t p n` compares n bits from t against marks
  i mod 104 in {0,14,47,57}, with offset p. `Pieces.fifth` allows five
  disjoint 624-tick perfect intervals in chronological order. Their
  phases may be unrelated and the gaps arbitrary. Four such intervals
  provide 48 units on each axis, so a complete aligned short test
  within the fifth forces the standard highway.
* `gap_blocks` gives at least m−4 Hamming mismatches on m successive
  full 624-tick blocks of any nonstandard trajectory, even if the phase
  is independently chosen on each. In particular, `hamming_gap` gives
  n ≤ 624 E + 3119 on **any** n consecutive ticks against any fixed phase
  with E discrepancies. Neither constant is asserted optimal.
* `robust_iff` characterizes standard tails by one interval satisfying
  624 E + 3120 ≤ n. The start is existential, not an effective negative
  decision threshold. No assumption was made that the seed translates.

Run `./check.sh <lean-path>` with built `RibbonWarm` and its dependencies.
