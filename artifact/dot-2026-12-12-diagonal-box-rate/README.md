# Parity-rounded query growth in a diagonal box

Import `BoxRate`; namespace `LangtonsAnt.RangePower.BoxRate`.
Use Lean 4.36.0 with `RateGain` and its prerequisites on LEAN_PATH.

If the n query sites in a window all lie in a box of a consecutive
x+y levels and b consecutive x−y levels, at most ceil(ab/2) lattice
points are needed to cover them. The two diagonal coordinates have
matching parity. The cover pairs adjacent x+y levels, with at most
one left-over level after pairing. Its length is exactly ceil(ab/2);
it may contain a spare point when the true box parity is smaller.

The right side of `gain_diagonal_box` is that parity-rounded box size:
when the SurgeRate cutoff holds, floor(log₂ n)·2^k ≤ ceil(ab/2).
`budget_diagonal_box` gives the corresponding scaled inequality at
the less restrictive triangular cutoff. Both apply to every window
on any board; the box may be selected after observing the window.
These inequalities concern a containing box, not the filled area
or the location of any particular hot path.
