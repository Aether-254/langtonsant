# Gulf: exact first deficiencies, in either of two rank regimes

Import `BasinGulfReport`, namespace `LangtonsAnt.Basin.Gulf`.
The sole direct prerequisite is `BasinReedReport`. All statements
here are symbolic. No table is used to exclude either regime.

## Escape and the exact split

`Reed.Cap s w` bounds the separation of any two queried sites on
a **common row or common column** by w, throughout the orbit. It is
not a bound on diagonal rank. On an arbitrary board with a finite
global axial cap, `escape` gives one rotation and sign q for which
`Gone` holds: the head tends to positive infinity in x and negative
infinity in signed height. The sign leaves the ordinate unchanged
for false and negates it for true. Each fixed column has only
finitely many occupied sites; a recurrent site would force recurrent
pairs violating the cap. After the final visit to any given column,
an unbounded eastward trajectory must stay on its eastern side. A
quarter turn gives the second escaping coordinate.

Now assume finite support, w≤11 and a global axial cap.
`witness_iff` identifies nonstandard motion (not eventually standard)
with a fixed rotation and sign satisfying Gone and one of the
following two alternatives. In these coordinates write (x,a) and
(X,y) for the signed sites of an anchor and its first deficient
column, and call x+a and X+y their ranks.

* **Sinking.** Signed rank is unbounded below. If necessary a
  further physical quarter turn with sign reversal negates rank.
  `Sinks.series` gives a chosen sequence of records, indexed by n,
  whose minimum ranks X+y ≤ −n−14 and anchor ranks x+a ≤ −n
  tend to minus infinity. No claim is made that all times or all
  columns have ranks tending to minus infinity.
* **Paired.** Signed rank on the trajectory lies in some bounded
  interval. There are least and greatest recurring ranks L,H.
  `Paired.band` gives eventual containment in [L,H],
  `Paired.recur` gives arbitrarily late hits of L and then H,
  and `Paired.gap` and `Paired.even` give H−L even and ≥14.
  `Paired.series` simultaneously provides two sequences. In the
  first, the ranks of anchor and first minimum are L+14 and L.
  In the transverse frame, rotated as specified by `Grid.roll q`
  and with the opposite sign, the ranks are −H+14 and −H. These
  sequences need not be synchronized in physical time.
  This statement retains the width-14 endpoint.

`incompatible` excludes both regimes holding in the same fixed
frame. For a merely eventual cap, `tail_iff_witness` applies the
split on a state reached at some suffix time. Prefix statements
are then measured from that shifted state.

## Individual records and virginity

Every sample has x<X and **exact equality** x+a=X+y+14. Column X
is the first column at or east of x whose rank is more than 13
below the anchor. The ordinate y is its actual minimum over the
whole trajectory, not a bound used to search for a low point.
`Sharp.first` retains all first-deficiency inequalities;
`Sharp.edge` and `Sharp.bounce` retain the one-hit cut and forced
two-turn excursion. The sinking proof first locates the actual
minimum, then interpolates the anchor by unit rank changes on the
way to that column. In the bounded case recurring extrema supply
the exact intermediate anchor level, and the first low column
sufficiently far out has minimum exactly L.

In every selected sequence, n≤x and a≤−n. Through time n
**inclusive**, at the anchor the entire eastern half-plane from
x−n and the entire region of signed height ≤a+n are still white,
and the head is strictly outside both. The exact transverse cut
after rotation is −a−n. The corresponding larger-coordinate cuts
X−n and −y−n at the endpoint are virgin as well. See `Virgin.white`,
`Samples.frontier` (arbitrary independent time and margin), and
`Sample.both_late`. The basic record is a spatial statement, not
an assertion about the chronological order of its two occurrences.

## Classification is still conditional

For 10≤w≤11 and **either chosen sign** t, `classifies_iff` gives:

    Reed.Classifies w ↔ NoLedge w t ∧ NoSink w false ∧ NoSink w true

Here Classifies means that, for all finite-support starts, eventual
axial cap w is equivalent to eventually standard motion. It does
not assert that all such starts meet the cap. The one-sign saving
applies only to fixed recurring ranks: the other signed sequence
is already present in the paired alternative. Both signs remain
explicit for the unbounded descent. No exclusion is asserted here.

Run `bash check.sh` here or `bash check.sh --direct` with Lean
4.36.0 and prerequisite oleans on LEAN_PATH. The script verifies
the manifest, rebuilds all ten modules with warnings fatal and
audits their theorem dependencies.
