# The least board realizing one complete two-sided pose path

All theorems here are in `LangtonsAnt.Bilateral.Trim`. The state s
and candidate replacement r live in **one absolute coordinate frame**.
`Both s r` requires equality of position and direction at **every**
nonnegative time from s,r and from `reverseC s`,`reverseC r` separately.
Reversal flips the current square and uses the opposite outgoing
heading. There is no freedom to move the origin, turn the frame, or
shift the phase or time. Both boards can be infinite.

## Exactly which data matter?

`paths_iff` characterizes this relation by equal starting pose and
equal initial colors on `Body s`, the union of all queried sites
in both views. In particular all read colors, periods, displacements,
and the two kinds of onset are preserved. The unknown off-orbit
ink is completely free, including at infinitely many sites.

The state `least s` whites out exactly the off-orbit marks. It
preserves both paths and its black set lies in every matching board
(`same`, `minimal`). It is the **unique** such state with no unqueried
ink (`canonical`). Erasure commutes with evolution and reversal
(`later`, `reverse`). This uniqueness does not hold for the bare
numerical clocks or strip labels alone.

## Finite recovery and conjecture scope

* `mandatory_exact`: along an immediate standard phase i < 104, the
  entire set of **currently black** cells that will ever be queried
  is the finite placed mask. No finite-support premise is used.
* `Marks.exact`: given any two known phase times a,b and their phase
  numbers i,j, `snapshot s a i b j` recovers `least s` exactly. It
  gathers the two finite departure lists and the two terminal masks,
  then filters the resulting cover using the **ordinary** s board.
  Off the initial head the reversed board agrees with s; at that
  head the forward list alone suffices. Repeated sites are harmless.
* `canonical_fit`: at canonical phase-zero times a,b the mask sizes
  are each 16 and each mask lies within centered Chebyshev radius 6.
  Thus at most a+b+32 black sites suffice at radius
  ceil(max(a,b)/2)+6. These are upper bounds; overlap or repeated
  visits do not require extra sites.
* `finite_ink` is unconditional: eventual standardness on both
  sides forces only finitely many initially black sites on the
  complete queried set, even if s has infinitely many other marks.
  The **converse uses the finite-board highway conjecture**. In fact
  the equivalence for every board is equivalent to that open
  conjecture (`conjecture_iff`). Equivalently it suffices to settle
  finite boards with no off-orbit ink (`bare_iff`).
* `witness` and `finite_iff` transfer a pair of same-direction
  standard tails with arbitrary strip placement, length and physical
  clocks to a finite board. No separation lower bound or completeness
  of the earlier clock tables is required. This is not an assertion
  that arbitrary such parameters are attainable.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`BilateralEnds`, `HairpinGap` and their dependencies. Both local
modules are rebuilt and all 70 theorem axiom reports compared exactly.
