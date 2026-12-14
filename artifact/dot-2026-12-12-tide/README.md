# Three units per visit, sixteen per seam

Use `TideAll` to import every theorem. All the following estimates use
span W = maximum transverse coordinate minus minimum, not the number
of occupied levels. They are necessary conditions for translating
tails; they neither assume least period nor prove universal capture.

* `LangtonsAnt.OddTransit.Tide.period_width` gives **16W ≤ 3P + 24** for
  every consistent diagonal word (k,−k), of either sign. It also gives
  **2q + 2((k−q) mod 2) ≤ P** with q = max(8W−10,0) div 3.
  `physical_width` gives the corresponding result for a finite-support
  translating tail with |vx| = |vy| > 0 and its exact band witness.
  `difference` operates directly on any two phases in the tail.
* `LangtonsAnt.RankPorts.TwinWall.tide_flank`, `tide_profile` and
  `tide_flank_difference` give **16W + 112 ≤ 3P** for absolute drift
  (2,2). The corresponding three-cell results in
  `LangtonsAnt.RankPorts.Vault` are `tide_width`, `tide_physical` and
  `tide_difference`, with **16W + 126 ≤ 3P**.

## Finite check

On the same odd-row rosters as the 26/5 proof, change the face
charge to cost three per visit and require neighboring faces to pay
sixteen. If the previous estimate holds, any deficit in the new one
has exactly two spare phases, and each matched pair points either
entirely into the seam or entirely away. Both pairs cannot point in
under a deficit. Only two or four of the six white labels are then
active. `TideCheck` searches every split of every ordering of the
active labels. It is important to check both alignment bits using
the *same* possible predecessor of each intermediate black. The two
bits describe the actual lower and upper rows, not two independent
existential tests. `TideDuo` proves the joint test from physical
ordered ranks, and `TideGrid` verifies all deficits by kernel reduction.

## Reusable lemmas

* `DiagonalFrame.normalize` transforms a signed diagonal consistent
  word to one with positive horizontal drift of the same magnitude,
  period and exact width, via physical realization. No monotonicity
  of a downstream bound is necessary.
* `OddTransit.FaceLedger` telescopes arbitrary two-faced row charges.
  Its profile interface needs only lower bounds on increments. It
  applies to exact cut masses and to cumulative odd-row counts.
* `OddTransit.Tide.splice` at odd d ≤ n, with a,c already guaranteed
  below d and above n, gives **6(a+c)+16(n−d) ≤ 3P+16**. Use 37 and
  32 across two nine-cut windows for drift two; use 30 and 36 across
  nine and seven cuts for drift three. Congruence of the period
  sharpens the two additive constants.

## Replay

Lean 4.36.0. External imports are listed in the `lake build` line of
`check.sh`. With these compiled modules on LEAN_PATH, run
`bash check.sh --direct` to verify the hashes, build every module
in a temporary directory, and audit theorem axioms.
