# Positive upper speed implies eventual translating periodicity

For any finite-support initial board, positive **upper** speed is equivalent
to a translating periodic tail, and equivalently to the ballistic predicate
already defined in the repository. The speed condition only asks for
arbitrarily late single observations with n < D (|x_n|+|y_n|) for some fixed
positive natural D. It does not require a direction of escape or bounds on
backtracking between observations. In particular any nonperiodic trajectory
has radius o(n), not merely a sublinear subsequence.

The finite speed trigger counts east entries at fresh cuts at one horizon.
The spacing and packing arguments bound the number of distinct entry
histories in terms of their time spans and total crossings. Sufficiently
large displacement relative to elapsed time forces two equal normalized
stacks and certifies a translating cycle within the observed prefix.
Rotation covers all four coordinate directions.

Key theorems: `finite_speed_trigger`, `positive_iff_periodic`,
`sublinear_iff_nonperiodic`, `positive_iff_ballistic`, and
`highway_iff_positive_and_classification`. The final equivalence rewrites
the general conjecture as universal positive upper speed plus classification
of periodic tails. Neither remaining obligation is asserted here.

Verify using Lean 4.36.0:
`bash artifact/dot-2026-12-12-speed/check.sh`.
