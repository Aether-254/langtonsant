# Duo: matched nine-columns halve the finite slope surcharge

Import `BasinDuoReport`, namespace `LangtonsAnt.Basin.Duo`.
The only direct external dependency is `BasinFloodReport`.
The matching theorems are purely symbolic. The density theorems
still take the signed cone input `Cone.Checked`, supplied separately
by `BasinConeCertified`; they require no new numerical work.

## Bound

Let A≤x≤t≤B and start strictly west of A. Stop at the **first**
arrival N at B+12. In [A,B+12) require that every site queried
before N was initially white and that the vertical diameter of each
individual column's pre-N queries is at most nine (`Flood.Limit`).
Count K **distinct** columns in that same extended slab whose
pre-N vertical diameter is exactly nine (`Flood.Roster`).
For any queries at (x,y) and (t,z), both strictly before N,

    |y−z| ≤ t−x + 10 + 18 K.

The order of these two times is immaterial. `first_fan` gives one
roster and a simultaneous bound for all such pairs. `density`
specializes A=x and B=t. The ant may later visit any columns;
there is no finite-support, speed or future-motion assumption.
The improved coefficient here uses **first arrival**, not just a
pose somewhere past the slab. No optimality is asserted.

## Canonical pairing

Write (c,u) and (c,u+9) for the lower and upper contacts in a
diameter-nine column. Since the two first visits turn on white,
the checkerboard tag chooses the **same** horizontal neighbor at
both heights: d=c+1 if the axis parity is (c+u+1) mod 2, and
d=c−1 otherwise. At c the ant may have other contacts on the
opposite side as well. Uniqueness refers only to the selected
partner, not to geometric coincidence of four occupied points.

`low` and `high` allow the outgoing neighbor to have time N.
For c<B+12 the vertical neighbors in c cannot be at N. Two
different heights in d cannot both be at or beyond B+12 by time
N, since N is the first arrival there. Thus the two horizontal
neighbors are also strictly before N (`Ends.pair`).

The lower endpoint u is unique under the diameter bound. The
checkerboard choice reverses at d (`involution`). `relation` gives
the unique `Selected` partner of every member of an exact roster,
with `Selected.symm` reversing the choice. Only c=A can select a
partner outside that roster, namely A−1. This edge case does not
imply any diameter constraint outside the slab. The relation is
about the actual pre-N queries; the erased half-plane is used only
to transport the queried-white premise.

## Charge

The two-step descent uses the Flood argument on each sign. A
charged endpoint t has no cheap predecessor at t−1. If a witness
column c in [t,t+12) is itself t and is the right member of its
pair, the shared endpoints already give a free predecessor. Thus
a paid pair has both members at or east of t, both inside the
roster, and its left anchor in [t,t+12) (`Ends.billable`, `bill`).

The fund uses doubled units. Each member contributes the same
Flood potential, evaluated at the pair's left anchor, capped at 36
in doubled units. Mapping preserves both entries; it does not
deduplicate anchors. `pay` proves a fall of at least 12 in a
two-step charged descent, enough for the six-unit excess. The
boundary at x=t−1 uses the fund at x−1 rather than x; no full
two-step descent from that boundary is assumed. Monotonicity and
telescoping give 18 per true roster member without any extra
boundary charge. This is a finite necessary condition, not an
exclusion of all orbits of axial diameter nine.

Run `bash check.sh` here or `bash check.sh --direct` with the
matching Lean 4.36.0 toolchain and prerequisite oleans available
on LEAN_PATH. The script verifies the source manifest, rebuilds
the eight modules with warnings fatal, and audits the theorems.
