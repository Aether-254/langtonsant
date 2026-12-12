# Local entropy, horizontal row pairs, and steep crossings

All names below are in `LangtonsAnt.FinitePassage`. Run `bash check.sh`
here in the release tree with Lean 4.36.0. It builds the necessary small
sibling proof packets in a temporary directory, not the single-black
certificate targets.

A **fresh band** [A,B) starts strictly east of the initial head; the entire
half-plane x ≥ A is initially white. At the chosen horizon N, x(N) ≥ B.
Only times strictly before N count toward the estimates. N can be the
first far-edge hit. A finite initial support always supplies a fresh
threshold, but the local estimates need only the indicated whiteness.

## Local work

Suppose the trajectory has no periodic tail. Let D = B − A. In each
column suppose the heights of its eastward entries lie in H consecutive
integers; the offset may vary by column. Then `entropy_band` gives,
for every K ≥ 0,

    visits inside [A,B) ≥ (K+1) max(0, D − (H+1)^K).

In particular `entropy_scale` gives at least (K+1)D/2 visits whenever
2(H+1)^K ≤ D, i.e. Ω(D log D) for fixed positive H. Nothing is charged for
waiting outside the band. More generally, `alphabet_bill` allows arbitrary
sets of columns and arbitrary finite common alphabets up to recentering.

Proof: distinct normalized entry words are mandatory by finite passage
replay. There are only 1+H+…+H^K short words. All other columns have at
least K+1 entries and the corresponding observations are disjoint.

## Local shape

A hot pair means **two adjacent rows**, every cell on both across the
specified block visited more than K times. It does not require a single
traversal of the rows, or infinitely many visits to any fixed cell.

If the block stays in H rows and has no such pair, every individual
column has bounded local time (`Flat.no_pair_column`). Work downward
from the top. In each row some column has low visits either there or
immediately below. The latter gives a bound there as well, by vertical
port balance and the already bounded row above. Propagate from this
column in both directions with the two-wall current estimate.

Combining with distinct entry words, `cold_column_bound` bounds the
number of exceptional marked columns by a constant depending only on
H, D and K. Each marked column may have its own failed test block of
width ≤ D and its own offset. The block must lie strictly west of the
horizon head, and the marked columns must be on fresh cuts.

For a finite-support trajectory reaching arbitrarily far east with
uniformly bounded per-column vertical spread on x ≥ A, the following are
equivalent (`FiberBound.hot_iff_nonperiodic`):

* the trajectory has no periodic tail;
* for every fixed positive D and every K, every sufficiently far block
  of D columns contains a hot pair at some finite horizon.

The reverse implication uses that a tail of onset T and period P visits
each cell at most T+P times, including the transient.

## A slope trigger with no reference line

Suppose vertical spread is at most H separately in each column of a
fresh band, only during the observed prefix. There is **no** common
height interval, monotonicity or smoothness requirement. For any two
observations there ordered by horizontal coordinate, not necessarily by
time, write d = x₂ − x₁. With no recentered cut collision through N,
`BandFibers.slope_bound` proves for each k ≥ 0

    k |y₂ − y₁| ≤ d + slopeCost(k,H).

The constant is explicit but very large. Violation certifies a translating
tail with positive x drift, with one period already completed by N
(`BandFibers.slope_trigger`). To prove this, split the horizontal distance
into strides of k(2H)+1. Each stride sharing a visited row has transverse
change at most 2H. A stride failing the hot-pair test is exceptional and
pays only a bounded error: neighboring columns share a height by continuity,
so any fixed-width block has bounded total height range. The number of
exceptions is uniformly bounded by the short-word argument.

Thus for finite support, arbitrarily large d with d ≤ k |y₂−y₁| under
fixed k,H in such bands is **equivalent** to an eastward translating tail
with nonzero y drift (`steep_iff_east_oblique`). Allowing a rotation gives
exactly nonaxial translating tails (`steep_iff_nonaxial`). One finite
violation alone need not certify the nonzero y component.

This does not prove that arbitrary finite-support trajectories have such
bands, nor settle periodicity in an arbitrary-width axial strip.
