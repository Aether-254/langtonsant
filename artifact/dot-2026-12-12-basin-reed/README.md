# Reed: axial caps of ten and eleven, reduced to signed records

Import `BasinReedReport`, namespace `LangtonsAnt.Basin.Reed`.
Direct dependencies: `BasinCapeSplit`, `WidthTenConjecture` and
`SingleFlipReduction`. This is a symbolic reduction. It contains
no launch tables and assumes none of Cape's numerical obligations.

## Global versus eventual bounds

The distance tested is **only along one common row or one common
column** of the two queried sites; it is not a bound on arbitrary
pairs of sites and not an a priori diagonal strip assumption.

* `Cap s w`: every such pair, anywhere on the full trajectory, has
  distance at most w. Both times include time zero.
* `Tail s w`: this is required only for pairs of times at or after
  some T, i.e. a global cap on the state reached at T (`tail_iff`).
* `Away s w F`: both times at or after some T **and** both sites
  outside a fixed finite list F. For every F, `away_iff` identifies
  this with Tail, on arbitrary boards. If any site is recurrent,
  there are two recurrent sites outside F with distance greater
  than w on a common axial line. Otherwise F is eventually avoided.
* `standard_tail` proves the forward implication from eventual
  standard motion to Tail whenever w≥10. It need not give a global
  cap on an initial transient.

## The exact open conditions

For w=10 or 11, `no_records_iff` proves
`(∀ q, NoRecords w q) ↔ Classifies w`. The right hand side means
that **for every finite-support initial board** eventual axial cap w
is equivalent to eventually standard motion. It does not assert
that all finite boards satisfy either condition. The left hand side
excludes cofinally many first deficiencies in each sign on every
finite-support orbit with a global cap. Equivalently, by
`Classifies.nonstandard`, classifying at w says each nonstandard
finite-support orbit exhibits arbitrarily late axial gaps at least
w+1 outside every fixed finite list.

Heights are signed: for q=false use the actual ordinate; for q=true
negate it. `Angle s q A` says that x+a ≤ X+y+13 whenever A≤x≤X
and (x,a),(X,y) are seen in those coordinates. These are spatial,
not temporal, comparisons. Every eventually standard orbit has
both eventual angle bounds. In the converse direction, start with
a finite board and unbounded eastward motion, and choose a sign
admitting simultaneously arbitrarily far east and arbitrarily low
signed heights. Two angle bounds, one in that orientation and the
other after the prescribed transverse rotation, give an eventual
diagonal strip of width 13, hence standard motion by the certified
strip theorem. The axial cap supplies a suitable sign, and one
initial rotation always supplies an unbounded eastern component.

`Cap.records_iff` makes the witnessing rotation and sign explicit.
The clause `Records s w q` requires arbitrarily far-right x for
which s starts to its west, the half-plane from x onward is white
at time zero, and x+a > X+y+13. Column X>x is the first such
deficiency for this anchor, y its least occupied signed height.
Each intervening rank is at least X+y+2 by the first white turn
and checkerboard parity. With w≤11 even equality at the anchor
is impossible. In particular the previous column has signed
heights ≥y+3. Its point y+3 occurs at most once; if present it
forces a consecutive two-white-turn excursion through y+3 and
y+4, with opposite order for the two signs.

## Stronger sufficient local barriers

`Rebound w d q` quantifies over **all** states satisfying a global
cap w. At a cut X the initial head is west of X, the eastern
half-plane from X is initially white, the signed heights of X are
in [y,y+w], the preceding column has heights ≥y+3, both columns
X and X+1 hit y, the cut parity is fixed, and the exceptional point
of X−1 is subject to the one-hit and two-turn constraints just
described. The requested conclusion is that no time reaches X+d.
This stronger exclusion has no finite-support assumption and need
not be necessary. The two depths u,v may differ. `classify`,
`ten` and `eleven` use both signed exclusions **as hypotheses**.
No width-nine table discharges them.

Run `bash check.sh` here, or `bash check.sh --direct` with the
matching Lean 4.36.0 toolchain and prerequisite oleans on LEAN_PATH.
The script verifies the manifest, rebuilds all eight modules with
warnings fatal, and audits the theorem dependencies.
