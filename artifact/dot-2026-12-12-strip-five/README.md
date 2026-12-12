# Five columns: a quadratic residence bound

For any segment of **n consecutive positions** in five fixed columns
and H ≥ 1 consecutive rows, with any initial board or heading,

    n ≤ 24 ⌊H²/4⌋ + 4H − 2.

There is also a bound with no prescribed height. Let M be the number
of distinct rows **other than the initial row** where the ant queries
at least one initially black cell in this segment. The queried
positions are those with indices 0 through n−2. Then

    n ≤ 96 M² + 448 M + 514.

Only the cells actually queried matter; the rest of the board may be
infinite. Neither quadratic bound is claimed to be sharp. When all
queried cells including those on the initial row were white, **55
positions is sharp**.

## Proof

* A vertical arrival and the next two moves determine a row update.
  The two touched cells are adjacent and flip, and the parity of the
  incoming column is fixed for each row. `StripFiveRow` and
  `StripFiveTrace` relate these updates to the actual walk.
* Pair each entry across a horizontal cut with the next return to the
  same side. Charge 1 for a pair at horizontal distance 1 and 5 for
  distance 3. Leave an unpaired terminal crossing free. A finite
  potential on 32 color masks, two row phases and seven request states
  proves that one more row adds at most six units of charge.
  `StripFivePrices` checks the inequalities and `StripFivePass`
  applies them, including to incomplete excursions.
* For a cut with L rows below and U above, the total number of crossings
  is at most 12 min(L,U) + 2, by applying the potential to the nearer
  side. Sum over the H−1 cuts and use alternation of the two axes.
  See `StripFiveCuts` and `StripFiveBound`.
* `StripFiveBarrier` checks that three monochromatic rows, entered at
  the first row through column 1 or 3 (numbered from 0), cannot be
  traversed, even with arbitrary legal re-entries. Four consecutive
  monochromatic rows work without the parity condition. Thus M marked
  rows off the initial row allow at most 4M+9 consecutive rows of
  vertical extent. `StripFiveSupport` and `StripFiveInk` use the
  rectangle bound after replaying with unqueried rows white.
* `StripFiveWhite` checks that a blank board has horizontal diameter
  at least five by step 55 for every heading. Starting north in column 3
  realizes exactly 55 positions before leaving to the right.

## Verification

Use Lean 4.36.0 with `Highway`, `StripFourBound`, `StripFourInkBound`
and their dependencies compiled. The latter needs the public
`StripFour.replay_on_queries` lemma.

    bash check.sh <absolute-precompiled-LEAN_PATH>

The script builds in a fresh temporary directory with warnings treated
as errors and compares the printed axioms with `axioms.txt`. The
standalone Python discovery script is optional. Its output reproduces
the 64 ticket rows:

    python3 -B generate_strip_five_prices.py | diff - <(grep '^  | .*⟩ => ⟨' StripFivePrices.lean)

The Lean checks use the literal table, not the generator.
