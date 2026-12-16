# Aggregate budget for distinct physical periods of one mask

Entry point `import NameTriangle`; namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check`.
Use `bash check.sh PATH` with **RosterNames** and its dependencies.
No numerical search is performed by this replay.

Let m be the literal primitive prefix of the prescribed mask l,
q₀=|m| and L=2*half(q₀) its shortest even stride. N is the previous
compressed candidate count `limit (half q₀) (fee m)`. The list
`roots l` is the earlier roster with duplicates removed; membership is
exactly `OccursWith l P`, so it counts feasible **least positive**
physical periods over all realizations, not arbitrary multiples or
the number of boards.

## Different roles of q₀ and L

A least physical period P is divisible by L (`root_stride`), since
translation restores the heading. But for counting, it suffices to
preserve the untagged record phase. Advancing both words by q₀
does that, even when q₀ is odd and the movement axis changes.
`Joint.rephase` performs this advance on m and then restores the
original ordered l, including when l was a repeated list.

Choose any corresponding primitive read word w of length P. The
P/q₀ literal rotations by 0,q₀,...,P−q₀ are pairwise different:
equality of two would give a smaller positive period of a shifted
primitive infinite read word. `wheel_distinct` formalizes injectivity.
All these words are in the exact ordered list `names l`. They all have
length P, and the list of lengths is exactly `roster l`. Therefore

    P ≤ q₀ · count(P, roster l).

The right hand side counts list positions, not distinct boards.
Slots for unequal lengths cannot overlap. Summing (`budget`,
`total_budget`) yields

    sum of distinct feasible least P ≤ q₀ · N.

In particular when q₀ is odd, L=2q₀ and **2k≤N** for any retained
pair with P=Lk (`odd_gain`). No such doubling is inferred from an
odd number of repetitions of an even primitive mask.

## Number of possible periods

Sort the distinct feasible P. Positive multiples of L must be at
least L apart, so twice their sum is at least L·t·(t+1), with t the
number of distinct periods. Combining this with the budget gives
`count_bound` for any nonempty input:

    t(t+1) ≤ 2N  when q₀ is even;
    t(t+1) ≤  N  when q₀ is odd.

Neither existence of a particular period nor sharpness is claimed.
