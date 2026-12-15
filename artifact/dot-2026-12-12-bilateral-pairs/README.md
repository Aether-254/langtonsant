# An exact finite test for simultaneous forward and backward phases

A two-sided standard encounter can be tested without searching over
boards, positions or headings. Work at one current state s, with the
release convention `reverseC`: the reversed initial state flips the
current bit and points opposite the next forward heading. Phase i
means the first observed color is `certifiedColor i`, and the entire
stream agrees with the successive certified colors.

For i,j < 104, `LangtonsAnt.Bilateral.compatibility` proves

* some finite-support state has forward phase i and reversed phase j
  **if and only if** the finite test `Safe i j` succeeds;
* necessity also holds for infinite boards (`allowed`);
* if a black budget m and head-centered Chebyshev radius r are imposed,
  the exact test is `Safe i j` together with
  `Within (joint i j) (0,0) m r` (`budgets`). One duplicate-free seed,
  `pairSeed i j`, attains both minima simultaneously.

Here the two phases are evaluated at the **same** instant, not at the
two endpoints of a positive-length overlap in the sibling packet.
`pair_law` gives the two outward period-104 displacements, with an
explicit common rotation back to the actual frame. This is not an
assumption that arbitrary finite boards eventually enter such a phase.

## Test

Rotate and translate the current state to (0,0), north. Each stream
prescribes bits exactly on an infinite union of arithmetic rays, with
a finite mandatory black mask. `centered` gives the full converse,
not only necessary observations. Correct the reversed mask by toggling
(0,0) to recover constraints on the original board. If either mask
assigns black at any site forced white by the other stream, the pair
is impossible. Otherwise the union realizes the two phases, with any
additional ink necessarily placed off both query sets. Membership on
each infinite query set is reduced to 104 integer ray tests by
`ray_iff` in `LaunchSlots` (in namespace `LangtonsAnt.Onset.Cost`).

## Replay

With Lean 4.36.0, run `bash check.sh "$LEAN_PATH"` with an absolute,
colon-separated path to precompiled `BilateralFacing` (bilateral),
`LaunchSlots` (launch-spectrum) and all transitive imports, including
launch-cost, onset-pairs and the release library. The script recompiles
all three proof modules and compares the complete audit.
