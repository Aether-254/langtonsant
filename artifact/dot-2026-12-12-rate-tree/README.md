# Constant-one branching bounds for stacks of every depth

Import `PassageTree` for the tree theorem alone, or `PassageExamples`
for the full API. Namespace `LangtonsAnt.FinitePassage`, plus
`.Catalogue` for prefix bounds. Run `bash check.sh "$LEAN_PATH"`
with Lean 4.36 and an absolute path containing built
`PassageTwins` (including `crossing_delay_bound`), `PassageQuiet`
and their dependencies. No generated tables or external solvers.

## Exact prefix theorem

Observe the ant at time N. Consider distinct fresh cuts in an initially
blank eastern half-plane, with the initial head west of it. Assume no
recentered stack collision through this horizon (`DistinctThrough`).
Fix **any nonempty normalized entry prefix** w. If r cuts have that
prefix and exactly h further entries at the observation, then

    r^(2^h) ≤ N^(2^h−1).

The statement is `descendant_power`; `level_power` specializes to all
cuts of depth h+1. For example depth three gives r⁴ ≤ N³, depth four
gives r⁸ ≤ N⁷. Initial entry heights, the western board, and subsequent
excursions can differ. Prefixes are list suffixes because the stored
stack is newest-first.

The stronger `descendant_cap` uses the executable integer bound
`branchCap N h`. Start at B=1. For each additional push use

    B ← floor(sqrt(B · (N−3B)))    if 4B ≤ N,
    B ← floor(N/4)                 otherwise.

Each child label z comes from a height difference 2z and costs its
parent slot at least 4·max(1,|z|) ticks. A fixed slot can be occupied
by at most one fresh cut at a time. Integrating the centered counts
of available children, allowing B cuts per child, gives the above
recurrence including its integer rounding correction. The power law
then follows from the simpler inequality Bₙ₊₁² ≤ N·Bₙ.

## Explicit bounds at each horizon

Write D(N,k) = Σ_{0≤j<k} (k−j)·branchCap(N,j). This is
`deficit N k`. For any chosen k, every earlier observation satisfies

    (4k+2) · directional excess ≤ N+1+4D(N,k),

unless a translating block has already been witnessed by N. The paired
version for the combined expansion of both ends of an axis uses 8D in
place of 4D. `headLimit` and `axisLimit` take the best of the finite
menu k=0,…,floor(log₂ log₂ N)+1 and the previous closed-form bound.
The menu need not be globally optimal. `adaptive_alternative` controls
all earlier observations and all subwindows at once.

`million_alternative`: for an initial box of radius R either a full
translating block is witnessed by 1,000,000, or every position to
that time has L∞ radius at most R+81,017 (previous closed-form bound
R+125,000). `million_window` bounds combined x-span expansion by
90,605 on any million-step window without a witness by its end. The
numerical values at one million and one trillion are kernel-evaluated
scalar bounds, **not** trajectories simulated for those horizons.

These are upper bounds on records absent a witness; no universal
translation or standardness conclusion is made.
