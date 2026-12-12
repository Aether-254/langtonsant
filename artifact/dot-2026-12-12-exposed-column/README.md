# A signed moment and ballot masks at an exposed column

Consider a finite prefix whose head starts west of column X and
never moves east of X. Whenever it reaches X, its weight is
in the aligned span [B,B+2m]. For each completed excursion back
west, the signed first moment of the column changes by exactly one.
This holds on arbitrary starting boards.

If the column starts white, the number of completed returns is
at most m(m+1)/2, even if the final excursion is unfinished. At span
14 that gives **28 returns**. After a completed return the possible
column masks lie in an exact duplicate-free ballot language.
Its sizes at spans 8, 10, 12, and 14 are **42, 132, 429, and 1,430**.

These ballot conditions are necessary; the proof does not assert
physical realizability of every listed mask or classify width 14.
The exposure requirement is essential: later visits after moving
past X are not constrained by this pass-count estimate.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0
and compiled `LangtonsAnt`.

`ExposedPorts` separates arrivals by height: the difference of two
negative prefix masses recovers the exact count at each even height.
Starting fresh the count at height `h` is bounded by
`min h (2*m-h+1)`. Up to the first record at `X+1`, the total
entries equal the completed returns plus one, with
`2 * entries ≤ m * (m+1) + 2`. These quotas are for a single exposed
column before that record; they do not bound later returns.
