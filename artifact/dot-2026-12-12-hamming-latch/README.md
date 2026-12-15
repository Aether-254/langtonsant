# Discovery clocks from any finite-occupation radius

Run `bash check.sh` here (Lean 4.36.0). The main namespace is
`LangtonsAnt.Hamming.Latch`. Both the initial board and the comparison
board may have infinite support. Throughout, choose **one fixed
reference board per window**. All bounds are uniform in that choice,
the ant's initial pose, and the time origin of the window.

## What is proved

Let H count the times in a length-n window at which the entire board
differs from the reference at most k cells. The radius-seven certificate
gives `seven_power` (restart at the window origin):

    H^d(k) ≤ (3 C(k))^d(k) n^(d(k)−1)
    d(0)=...=d(7)=1; d(k+8)=d(k+7)+d(k)
    C(0)=...=C(7)=7,189,549,636,383,720
    C(k)=max((2k+3)² · 4 C(7) + k, 2k C(k−1))  for k≥8.

In particular radii 8, 9, 10 have powers 2, 3, 4, respectively,
rather than the earlier 7, 10, 14. Use the smaller constants from
the radius-specific artifacts for k≤7. These exponents and constants
are upper bounds, not optimality claims.

Write L = floor(log₂(floor(log₂ n))), with Lean's `Nat.log2 0 = 0`.
`level n` is the maximum of:

* the largest k≤7 for which (k+1) times the direct hit bound is ≤ n,
  or 0 if none qualifies (the bounds are 3, 416, 10,600, 1,237,248,
  2,310,492,296, 4,140,402,194,944 and 7,189,549,636,383,720);
* 3L−24, (13L−163)/4, (33L−530)/10, (83L−1967)/25,
  (93L−2939)/28, truncating at zero and rounding down.

`level_sparse` says that for k = level n, (k+1)H ≤ n. Thus the mean
Hamming distance on any nonempty window is at least level n. More
precisely, `level_mean` lower-bounds the sum of lengths of any lists
covering the discrepancies, and `outside_mean` allows a finite list
of ignored cells with the corresponding loss. See also `snapshot_mean`,
`black_mean`, `finite_mean` and `imbalance_mean`. This is **not**
a pointwise divergence or a highway-entry theorem.

## Why the rate changes

`Base` takes a positive radius r with an absolute hit cap. For hits with
exactly k>r errors, restart on a comparison board at the queried pose.
A clock symbol records a time along that comparison, thereby revealing
one discrepant coordinate. Correct that coordinate and restart from the
same pose. Only k−r symbols are needed: the remaining distance costs
at most the base cap. Smaller hits are charged separately.

After j corrections allow the next clock B^d(j) ticks. If that fails,
the still unseen k−j discrepancies stay put throughout the block.
`Contact.delayed_block` lowers its radius to j. For regular hits the
product of clock-range sizes is B^(d(k)−1), since
d(k)−1 = d(0)+...+d(k−r−1). This supplies the recurrence above for
r=7 and works without modifying the prior contact-clock artifact.

The real-root heuristic is unnecessary. `degree_root` uses a rational
upper root a/b of X^(r+1)−X^r−1; here a/b = 1.2320547. `inflate_square`
absorbs the quadratic upper bound on the coefficient's bit length
by the factor ((K+1)/K)^(2k). `cutoff_power` and `affine_sparse`
then certify each listed slope and offset by integer inequalities.
