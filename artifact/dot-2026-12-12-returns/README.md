# Geometry of recurrence on arbitrary boards

Run `bash check.sh` here with Lean 4.36.0. These files use only the
release's `LangtonsAnt` module. Namespace: `LangtonsAnt.Returns`.

`Often s p` means that the same point p occurs at arbitrarily late
times. `Quiet s p` means the opposite, so it includes never-visited
points as well as points visited only finitely often. No finite support
assumption is imposed.

1. Every recurrent cell has **at least three recurrent nearest neighbors**
   (`quiet_closed`). After two putative quiet neighbors have been
   permanently vacated, both colors must still occur at the cell.
   The arrival axis is fixed. Two opposite-color turns of a fixed
   arrival axis use at least three directions, a contradiction.
2. Thus the quiet set is closed under the two-neighbor bootstrap rule.
   Every nearest-neighbor component of this set is a product of two
   integer intervals, possibly unbounded. In detail, `Closed.enclose`
   fills the rectangle between endpoints of any path in a closed set
   by copying consecutive rows or columns. `Closed.rectangle` and
   `Closed.product` give the interval and product properties.
   Distinct components have taxicab distance at least three
   (`quiet_separation`); consequently every point outside but within
   distance two of a quiet component is genuinely recurrent (`collar`).
3. If the recurrent set is nonempty and bounded above in y, **its
   highest row and the row immediately below it are fully recurrent**
   (`recurrent_rows`). This is a bound on recurrent points only.
   If the trajectory is eventually confined to a horizontal strip,
   either x tends to positive infinity, x tends to negative infinity,
   or the two recurrent rows exist (`Strip.trichotomy`).

No case is asserted to occur for a finite seed. In particular this is
not a proof that all finite seeds leave every finite box permanently,
nor that one-sided escape in a strip gives positive speed.
