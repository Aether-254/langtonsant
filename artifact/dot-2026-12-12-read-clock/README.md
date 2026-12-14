# Reading elapsed time and local time from a board snapshot

Run `bash check.sh` here with Lean 4.36.0. Namespace:
`LangtonsAnt.ReadClock`. The starting board is arbitrary. A window
of length n includes its initial observation but not its final one.

## Executable decoders

Supply the initial state s, final **board** c and a duplicate-free
finite list xs covering all changed sites. Extra unchanged sites are
fine. Neither the final pose nor the elapsed time is an input.

* `elapsed s c xs` returns n modulo **16** (`elapsed_run`).
* `localReading s c xs p` returns the visit count at p modulo **4**
  (`local_read_run`).
* `lowerTime s c xs ys` lower-bounds n. It sums the forced local
  residues over any duplicate-free probe list ys, then rounds up to
  the correct class modulo sixteen (`lowerTime_run`). The probes may
  include unchanged sites.
* `readCost m C s c xs` returns the accumulated site cost modulo m
  whenever the square test below holds (`readCost_window`). In
  particular **any** integer weight depending only on the column, or
  only on the row, can be read modulo eight (`axial_run`).

None of these functions simulates a trajectory. The first three
use closed-form weights and the [existing pose decoder](../dot-2026-12-12-board-trace/).
The general decoder uses finite integer sums from the coordinate axes.

For a kernel-checked example see `ClockExample.lean`. The board at time
25 from blank has **nine** changed sites. Its elapsed residue is 9,
so Hamming distance and the elapsed class alone would allow 9. Two
of those sites have visit residue 3, raising the sum to 13. Rounding
up forces at least **25** steps, attained by this window.

## The site formula

Let Δ(q) be the change of the black bit viewed as an integer. Let
σ(p) be +1 for a horizontal arrival axis at p and −1 for a vertical
arrival axis, determined everywhere by the conserved axis class. Let
I(p,s) be 1 when the incoming edge of s is on the horizontal east
ray or the vertical north ray from p, including each first edge.
The initial incoming edge is virtual. For t the final state,

    visits(p) ≡ σ(p) Δ(p) + 2 Σ Δ(q) + 2 I(p,s) − 2 I(p,t)   (mod 4),

with the sum only on the two **strict** rays. The correction depends
on heading, not merely the side occupied by the head. This is
`local_time` and `recovered`. In particular with the same incoming
correction and p unchanged, no changes on the rays force 0 mod 4
visits; precisely one change there forces 2 mod 4, hence an actual
visit (`silent`, `one_ray`).

The elapsed clock uses the fact that among each four consecutive
positions exactly one has both coordinates even. `SixteenClock.lean`
provides explicit position, direction and flip weights and verifies
their one-turn identity directly. The finite endpoint ledger needs
no assumption of finite initial support.

## Exact scope of optimality

Fix either conserved axis class a and a site cost C : Point → Int.
An **additive clock** means that one may choose arbitrary functions
W of the cell and P of the pose, fixed throughout that class, with
the one-turn identity

    C(q) ≡ P(q',d') − P(q,d) + turnSign(b) W(q)   (mod m),

for every allowed pose (q,d) in the class and either read color b.
Here (q',d') is the next pose and turnSign is +1 on white, −1 on
black. Thus summation gives a difference of pose potentials plus
weighted changes of board bits.

**Classification** (`classification`): such an identity exists if
and only if for **every** unit square, with D the sum of C at its
four corners, m divides 4D. This criterion is independent of a.

Necessity: compare both colors at each of the two opposite incoming
headings. It follows that m divides 4 W(q). Four same-color turns
around a square cancel the pose terms. Choosing white or black
according to the axis class covers both kinds of squares.

Sufficiency: split C into a column weight alternating in the vertical
direction, a row weight alternating in the horizontal direction, and
a remainder vanishing on both coordinate axes. The two alternating
terms are exact pose differences. Propagating the square rule from
these axes makes four times the remainder divisible by m at **every**
point. Signed integer-line primitives construct the remaining weights
and potential (`torsion_clock`, `sufficient`).

Consequences for counts of visits to a fixed mask:

* Total elapsed time has greatest additive modulus 16; a single site
  has greatest modulus 4; a single row or column has greatest modulus
  8 (`sharp`, `sharp_local`, `sharp_axial`).
* Every nonempty mask missing a whole row and a whole column has
  greatest modulus 4. This includes every nonempty finite set
  (`exact_cross`, `exact_finite`).
* For arbitrary nonempty Boolean masks the only greatest moduli are
  4, 8, 12 and 16, and all occur (`four_options`, `all_options`).
  For example, repeat any three selected sites of a 2×2 tile to
  obtain 12 (`sharp_tile`).

These optimality statements concern the specified **linear flip
weights plus pose** family only. They do not rule out other algorithms
or assert that an arbitrary supplied final board is reachable.
