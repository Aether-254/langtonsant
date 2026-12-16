# Inlet: the whole western side of an exact first deficiency

Import `BasinInletReport`, namespace `LangtonsAnt.Basin.Inlet`.
The sole direct dependency is `BasinGulfReport`. All results here
are symbolic. Coordinates (t,z) mean physical sites (t,sign q z);
signed height is unchanged for false, negated for true.

## What is bounded, and for which times?

In Gulf's chosen orientation, `Gone s q` means x tends to positive
infinity and signed height tends to negative infinity. Gulf proves
this orientation exists from a finite *global axial cap*, without
any support hypothesis. Consequently for every A all visits west
of A lie in a single finite time prefix. `western` bounds all of
their signed ranks from below by the starting rank minus the
prefix length: the rank changes by one per move. This is a bound
for a fixed A, not a lower bound uniform in all A.

Assume a finite-support start and axial cap w≤11 on the full
trajectory under consideration. A merely eventual cap requires
shifting to the corresponding suffix; all history statements then
begin at that shifted state. Write (x,a) and (X,y) for a Gulf
anchor and first low endpoint, so x<X and x+a=X+y+14.

* **Unbounded descent.** `deep` selects a sequence of sharp
  records as in Gulf, with both endpoint and anchor ranks tending
  to minus infinity. It additionally gives `Wall`: every occupied
  (t,z) with t<X has t+z≥X+y+2 on the entire trajectory, including
  all t<x. Start the first-deficiency search at A far enough east
  for a white half-plane. Place the threshold more than one below
  the uniform western prefix bound at A. A prior rank exactly one
  higher would be an exposed white corner with the wrong parity,
  even at A. No initial whiteness west of A is needed.
* **Bounded branch.** `fixed` uses a recurring least level L and
  Gulf's fixed-endpoint records, for which X+y=L. It only assumes
  the level is a lower bound *eventually*. All sufficiently far
  records satisfy `Skirt`: every occupied (t,z) west of X obeys
  z≥y+3, and a contact exactly at y+3 must have t≥X−3. Early visits
  below the eventual rank floor are allowed. Their heights cannot
  reach y+3 for sufficiently far-out samples, by the finite prefix
  bound. A possible contact at (X−2,y+2) would force an actual
  neighboring visit at (X−1,y+2), forbidden by the breach.
  No assertion of Wall is needed in this branch.

Both selections retain the exact gap and simultaneous eastern and
transverse virgin margins through the prescribed time, as packaged
by `Gulf.Sample`. Wall implies Skirt.

## All contacts at height y+3 west of X

`layout` applies to a Skirt sample of index at least three, so the
start is west of X−3 and the cut there is initially white. There
are only the following alternatives, as exact *sets of columns*:

* Empty.
* {X−1}. The contact is unique, x<X−1, and the two white turns in
  `Cape.Bounce` are forced. These first two options make up `Near`.
* {X−3,X−2}. Both contacts are unique, x=X−1, a=y+15, and the
  preceding column has signed heights at least y+15−w. These
  contacts force a four-pose return with both interior turns white.
  In relative coordinates (t−X,z−y) the lower-sign trace is

      (−2,4) (−2,3) (−3,3) (−3,4)

  and the upper-sign trace has the opposite order. This last
  option is `Remote`; it is impossible under Wall.

## Conditional tests only

For 10≤w≤11, `classify` uses two hypotheses with freely chosen
depths: a `Block` rule rejecting both layouts in one chosen sign,
and a `Dam` rule rejecting just the stronger Wall and Near layout
in the opposite sign. The bounded branch has records in both
signs, so one full test suffices there. Neither local rule is
numerically certified in this packet. No existence of such
records, general classification, or general highway theorem is
asserted.

Run `bash check.sh` here or `bash check.sh --direct` with Lean
4.36.0 and prerequisite oleans on LEAN_PATH. The script verifies
hashes, rebuilds all seven modules with warnings fatal and audits
the theorem dependencies.
