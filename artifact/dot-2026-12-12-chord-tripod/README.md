# One tripod, all width thresholds

`import ChordTripod`; namespace
`LangtonsAnt.Oblique.Chord.Tripod`.

The fixed-start three-point theorem checks **every** triple at
a given width. On a nonaxial translating tail the quantifiers
can be reversed: **one** triple is enough for **every** width.
Neither the choice of sign nor the intercept is prescribed.

Suppose `HighwayFrom s t P (m,n)` with P positive and both m,n
nonzero. No finite-support assumption is needed for the following.

* `all_thresholds`: choose two phases i,j in [t,t+P). Put
  k = ⌊P/2⌋ and take the observations at

      i,    j + kP,    i + 2kP.

  There is a choice of i,j for which these three positions fit an
  admissible signed strip of normalized width α/β if and only if
  **some infinite suffix** fits, simultaneously for all natural
  α,β with β positive. The finite check is `Chord.anyTest`.
  Its input is just the three coordinates and the price. The
  existence of an appropriate triple relies on the stated
  translation hypothesis; three arbitrary samples are not enough.
* `universal` and `Universal.horizon`: for each T ≥ t the same
  construction works starting from T. All three sample times are
  strictly less than T+P+P².
* `window`: fitting the first P+P² positions from any such T is
  equivalent to fitting the entire suffix from T. A different
  normal can be selected for each queried threshold.
* `uniform_iff`: on finite support the existence of such universal
  tripods at every sufficiently late start with a single fixed
  period parameter is equivalent to a nonaxial translating tail.
  This does not decide whether a previously unknown tail exists.

## Geometry

In the orientation with m,n of opposite signs set p=|n|, q=|m|.
Among the P phases choose the smallest and largest projection
px+qy. Write (x,y) for their displacement. Alternating move
axes imply |x|,|y| ≤ ⌊P/2⌋. Fitting both low observations and
the translated high one with any positive normal (a,b) forces
the normalized cost to pay for

    ax + by + k |aq − bp|.

Using a(px+qy) = p(ax+by) + (aq−bp)y and the analogous identity
with x interchanged shows the price already covers the entire
projection span in direction (p,q). In the other orientation the
two low sites alone give a comparable pair whose coordinate gap
is large enough. The reverse implication is immediate by taking
three members of the tail. A strip fitted at a later time extends
back to t by periodic projection (`eventual`).

## Reproduction

Run `bash check.sh` under Lean 4.36.0. The only direct dependency
is `ChordReady` from `dot-2026-12-12-chord-decision`; no numeric
check, extra postulate or Mathlib is used.
