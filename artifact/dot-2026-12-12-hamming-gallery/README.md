# A finite codebook for a window of snapshots

Run `bash check.sh` here with Lean 4.36.0. Namespace
`LangtonsAnt.Hamming.Gallery`; the recurrence and coefficient are
those of `LangtonsAnt.Hamming.Latch`.

Take n successive snapshots of an ant on any board. Choose a list
of M comparison boards, with no support restriction. **The list can
be chosen after seeing the entire window, but the same list must
serve the whole window.** At each time independently choose any
entry. `Fits` means that the declared nonnegative integer error at
each time covers all cells differing from some such entry. It does
not require the nearest entry or a causal coding rule. Index bits
below measure the choice among entries, not the cost of storing
the boards.

## Rate versus mean error

With d and C from the radius-seven discovery clock, `mean_covering`
specialized to `Latch.seed` gives

    mean error ≤ k  ⇒  n ≤ (2(k+1) C(k) M)^d(k).

This requires only a bound on the **mean**, not the maximum.
Indeed, at least n/(k+1) snapshots must be within k changes of the
list. A scaled union bound applied to the discovery clock at rate
2(k+1) handles that many hits. For a worst-tick guarantee, `covering`
removes the factor k+1. At radius seven, the direct bound is better:
if M ≤ 2^m, `seven_bits` gives floor(log₂ n) ≤ m+56 whenever the
mean error is ≤7. For general k, `mean_bits` gives
floor(log₂ n) ≤ (m + 58 + floor((162k+k²)/32)) d(k).

## A growing library

Put L = floor(log₂(floor(log₂ n))), taking log₂ 0 = 0.
For any natural w, allow an index of 247·2^w−58 bits. Thus even w=0
allows a choice among 2^189 boards. With l = max(0,L−w), take k to
be the largest of the following, truncated at zero and rounded down:

    3l−24, (13l−163)/4, (33l−530)/10, (83l−1967)/25, (93l−2939)/28.

`level_thin` proves (k+1) times the number of radius-k hits to the
entire list is at most n. `level_mean` lower-bounds total error by
k·n, even if a different entry is used at each tick.
`half_mean` specializes to w=floor(L/2) and a list of cardinality
at most 2^(2^floor(L/2)), retaining the lower level at ceil(L/2).

The proof absorbs the index bits into the logarithm of the cutoff:
58 + m ≤ 247·2^w. The quadratic envelope in the Latch proof still
holds with 247 as constant term because 32·247 ≤ 89² and every
slope here uses K≥89. This is an average and counting result only,
not a pointwise lower bound for all sufficiently late times.
