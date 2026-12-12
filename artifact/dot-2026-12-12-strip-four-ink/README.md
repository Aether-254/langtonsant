# Four columns: optimal affine bound in terms of initial black cells

For a segment of **n consecutive positions** in four fixed columns, let
**M** count distinct initially black cells inspected in the segment.
Only positions 0 through n−2 need be inspected. Then

    n ≤ 30 M + 26.

The board outside these queries may be arbitrary, even infinite.
In particular, if only M cells in the four columns are initially black,
the ant leaves those columns by time 30 M + 26.

Both constants are sharp for affine bounds. An all-white example stays
for 26 positions. For every k ≥ 0, a finite board with exactly 8 + 2k
black cells stays for 196 + 60k positions and leaves on the next step.
Thus no smaller slope works even after changing the additive constant.
The theorem does not assert that the affine bound is attained for every M.

## Proof outline

Use the checked four-column return language and its timed row projection.
A pair of prices on each admissible cut word accounts for the two
orientations. One side's time plus its incoming price costs at most 42
plus 30 per initially black cell on that side. The starting row joins
the two prices, leaving 25 transitions, or 26 positions, of overhead.
A replay with every uninspected cell white removes any support hypothesis
on the original board. The sparse witnesses traverse each added pair of
single-black rows in three 20-step passes.

## Verification

Use Lean 4.36.0 with precompiled `StripFourSmall`, `StripFourWitness`
and their dependencies from strip-four-exact and strip-four-tall:

    bash check.sh <absolute-precompiled-LEAN_PATH>

Both orientation checks use a 4096 MB limit; the others use 1750 MB.
The script builds in a fresh temporary directory and compares the
printed axioms with `axioms.txt`. The two finite checks require no
axioms. The public estimates use only the ordinary Lean axioms.

The optional Python discovery script imports `generate_strip_four_rates`
and `generate_strip_four_trie` from strip-four-tall. With that folder
on PYTHONPATH, `python3 -B generate_strip_four_black.py` prints the
declarations from `private def f1 : Price` through `def rate : Rate`
in `StripFourInkRates.lean`. The kernel checks the actual table in the
source, independently of the generator.
