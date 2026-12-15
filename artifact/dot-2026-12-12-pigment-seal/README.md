# A fourteen-dot positive stencil with a three-stripe checksum

Import `SealRepeat`, namespace `LangtonsAnt.Pigment.Seal`.
The executable `badge X Y ps` uses only reported black coordinates.
Under the precise `Fresh` and `Reports` premises, a passing badge
recovers the head at (X,Y), facing east, and a matching standard
entry footprint. Its Boolean input does not include a head or
orientation.

* `Fresh` requires the starting head to be west of X−1 and north
  of Y, and the two entire columns X−1,X and the entire row Y
  to be initially white.
* `Reports` requires a genuine exact terminal report on those three
  stripes and in the future live half-strip. The test checks fourteen
  prescribed black offsets in that footprint, whiteness on every
  other live cell, and three signed stripe residues. The reported
  stripe list may contain additional black sites. This is not a
  certificate from any fourteen observed black dots.
* `badge_iff` and `positive` prove recovery and eventual standardness
  under those premises. `Hits` allows the four rotations.
* `Hits.phase` gives agreement of phases mod 104 for **any** two
  valid hits on one orbit. `slots` says that on each finite-support
  orbit, after some cutoff, valid hits occur exactly at one residue
  class mod 104 if the orbit is standard eventually, and never
  if it is not. The cutoff is existential; an early failed test
  is not a negative decision.

The first-read table is an ordinary kernel reduction. There is no
Control assumption from the width-14 experiment. Run
`bash check.sh "$prior_olean_paths"` with Lean 4.36.0 and compiled
`PigmentBoard`, `PigmentStripe`, `FourteenSeed`, `TimeReversal`,
`SingleFlipReduction` and their dependencies on the absolute path.
