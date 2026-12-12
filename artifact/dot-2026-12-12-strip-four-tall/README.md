# Exact dwell capacity of tall four-column rectangles

For every H ≥ 13, the maximum number of consecutive positions
in a 4-by-H rectangle is **34H − 150**. The upper bound holds
on arbitrary boards, including infinite ones. The same number
is attained by a finite-support board, at any translate of
the rectangle. This improves the earlier 42H−40 upper bound
in this range.

The upper proof prices realizable vertical row words with a
weighted trie: a 13-depth row inequality gives the base and
the increment. For the lower bound, explicit checked tapes
compose upward, downward, and upward passes. Each extra pair
of rows contributes 28+12+28 moves. The statement does not
cover exact maxima for heights below 13.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0,
with the earlier `StripFourCuts` and its dependencies compiled.
One checker uses a 4,096 MB limit. The two Python table generators
are optional; their output is not trusted by Lean.
