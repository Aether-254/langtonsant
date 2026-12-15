# A partial inverse from the true first-visit phases

Import `RippleBands`. Namespace `LangtonsAnt.Ripple.Fibre`.

## What is observed

`Profile a U` says exactly that at times U+104j+i, 0≤i<104,
the current site was never queried earlier in the **whole orbit** iff
86+i occurs in `Garden.timetable`. The first 104 bits are repeated
starting at U; this does not prescribe earlier bits, colors or poses.
A first visit is neither a first black read nor a bounding-box record.
Every eventually standard orbit has such a profile (`eventual_profile`).

The following implications do **not** assert that this signal forces
the orbit to translate.

## Class counts and inverse statements

* Without any profile assumption, for a translating tail of positive
  period P starting at T, an eventual gain of K distinct queried sites
  every P ticks is equivalent to the normalized word having K occupied
  classes modulo the full displacement (`occupied`). This counts all
  classes, not only odd-multiplicity classes contributing to black mass.
* Given the profile, every positive eventual read or translating
  period has the form P=104k. The normalized word has exactly 22k
  occupied classes. `Profile.representatives` gives every rank-zero
  phase, accounting for the rotation from U to T. In particular their
  counts in the four time residues aligned to U are (6k,5k,6k,5k).
* With finite initial support, a positive eventual read period
  below 208 and this profile force eventual standard behavior.
  `Profile.two` proves the same conclusion without a period bound
  for a translating tail with displacement rotating to (2,−2)
  in a signed transverse band of span at most 21.
* `Profile.axial_two`: a finite-support translating tail with
  displacement (2,0) and the profile requires y span at least 23.

## General strip estimates

Take integers A,B,C,E with C B−E A=1. Suppose the physical drift
is d(B,−A) with d>0 and H=A x+B y lies in [L,L+W] on the first
period of the translating tail. No sign restriction is placed on
the tangent or L. `Profile.prices` gives

    12k ≤ d floor((W+2)/2),   10k ≤ d floor((W+1)/2),
    24k ≤ d(W+2),             22k ≤ d(W+1).

If the initial support is finite and d floor((W+2)/2)<24,
`Profile.rigid` forces P=104, standard diagonal displacement and
eventual standardness. When A and B have opposite parity,
`Profile.mixed` gives P≥208, 12k≤d floor((W+1)/2) and 48≤d(W+1).

The proof injects full translation classes into integer row/lane
slots. Every two ticks change each Cartesian coordinate by ±1.
Fixing time modulo four therefore fixes the parity of any linear
coordinate. Both coefficients of the drift are even, and so is d.
Only d/2 lane addresses per row are available to a single quarter.
When A and B have opposite parity, the two six-per-block quarters
must occupy opposite row parities. For diagonals,
`Profile.diagonal` also specifies which wall-relative parity carries
the twelve-per-block representatives.

## Replay

Lean 4.36.0. With `RippleTimings`, `RippleStandard`,
`PeriodicGrowthResidue` and `DiagonalMultipleLanes` and their dependencies
already built on LEAN_PATH, run `bash check.sh --direct` for a clean
module replay, manifest check and axiom audit.
