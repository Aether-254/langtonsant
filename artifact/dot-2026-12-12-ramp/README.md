# Forced peak records and a ten-letter block

Consider a finite-support ant staying, from time T, in the tube
B ≤ ax+by ≤ B+W. Write c=b−a. The new obstruction applies on
the shallow side 0<a<b, 3c≤b. A candidate peak p has
x+y+1 ≡ axisParity (mod 2), and
k=B+W−ax−by satisfies 0≤k<c and W+23c<16b+k.

* `Tube.ramp_east`: for east escape, **every** sufficiently far
  candidate is actually visited. It is the first arrival at its
  column and is visited exactly once from T onward. The exact lower
  partner p+(−24,8) is visited earlier, at a westward Meridian
  corner (`Choice`). These are statements about positions and times,
  not just ranks in the tube.
* `Ramp.Ten.word`: at such a peak i the reads i−4 through i+5 are
  **WBBWWWWBBW** (W is white, B black). The double square supplies
  the middle six reads. A nonreturn to the peak and two opposite
  arrivals determine the adjacent four.
* `Tube.ramp_pairs`: every positive-coefficient tube has this
  eventual eastern property or its half-turn, the latter applying
  to west escape and the opposite supporting line.
* `Ramp.center`, `Ramp.upper`, `Ramp.lower`: in the eastern
  orientation the gaps are at most 16, 17, 31 columns, respectively,
  on the following triples (a,b,W):
  (7,8,104), (15+14j,17+16j,224+210j) for j≥0, and
  (13+14j,15+16j,194+210j) for j≥1. Each bound means every sufficiently
  far interval of that many consecutive columns contains such a peak.
  These follow from a parity-preserving rounding lemma. In the last
  family a zero deficit is not allowed, so we shift the candidate by
  (−15,13), losing at most fifteen columns.

The mechanism is to apply the asymmetric detector contrapositively
through the first arrival at the peak column. Missing the top
corner would force a standard tail. Missing the bottom partner would
also force a standard tail. Either contradicts the unequal slope.
The resulting candidate restrictions are necessary conditions;
there is no assertion here that any of these triples is realized.

## Replay

With Lean 4.36.0, run `bash check.sh PRIOR_LEAN_PATH BUILD` in
this directory. Use an absolute colon-separated Lean path containing
`MeridianDouble`, `GapPrice`, `TenCrossing` and their imports,
including the sibling meridian, gap and prior strip certificates;
BUILD must be empty or absent. The six source files are rebuilt with
warnings as errors and the final axiom audit must match `axioms.txt`.
The four examples exercise strict inequalities, not a brute-force
criterion for actual orbits.
