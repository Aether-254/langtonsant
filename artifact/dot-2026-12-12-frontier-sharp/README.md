# The first four fresh-frontier charges are exactly 2, 4, 6, 6

Run `bash artifact/dot-2026-12-12-frontier-sharp/check.sh` with Lean
4.36.0. This uses the local `Charge` interface of the low-twelve packet.
Depth is zero-based: reaching x=3 in a white x≥0 half-plane is depth 3.

The theorems `VirginCorner.depth_zero` through `depth_three` characterize
each charge by an equivalence, for every natural cost m. The lower
bounds use stripe pairing, the two- and three-column certificates and
monotonicity. Upper bounds are actual finite seeds, not arbitrary
boundary inputs:

- `singleSeed` starts facing south at (−1,2), with only that site
  black. Returns at times 3 and 11 show tightness for depths 0 and 1.
- `notchSeed` starts facing north at (−1,4) with eleven black cells,
  all at x<0. At time 55 it reaches (3,3). At time 123 it is at
  (−1,1) with just six black cells in the entire x≥0 half-plane.
  These claims are kernel-checked by `notch_check` on the executable
  finite implementation and lifted to real board semantics by
  `Charge.upper`.

In particular two marks per column fails at the fourth column.
This rules out neither unbounded charges at greater depths nor
stronger pointwise floors for sufficiently late boards.
