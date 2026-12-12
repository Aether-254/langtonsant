# Eventual lower bounds on black support

Theorem `LangtonsAnt.LowBlack.eventual_three` is unconditional: on **every**
finite-support orbit, at all sufficiently late times any list covering the
black cells has length at least three. The cutoff may depend on the seed.

`eventual_four_of_half` gives four under a **finite one-sided test**. With the
ant at the origin facing north, take exactly the points `q = (x,y)` with
`y ≥ 0` such that both `q` and `(-x,-y-1)` occur on the blank trajectory.
For each such point, it suffices that the run initialized with that single
black cell eventually leaves every bounded horizontal *and* vertical strip.
`finite_test` proves this set has a finite list representation; it is not
an enumeration, and the packet does not evaluate the individual tests.

## Argument

1. If snapshots with at most k black cells are cofinal, the board-trace
   displacement bound confines their heads to a finite box. Fix a common
   pose and a maximal list of black marks along a cofinal subsequence.
   Thereafter the snapshots stabilize on each fixed finite region to this
   **core**, yet are eventually different from it by board injectivity.
2. The signed stripe invariant forces a second black mark on each remote
   occupied row or column. Thus, if the core has m marks, m+2 ≤ k.
3. Every late selected snapshot has extra black marks on **both** the
   forward and backward trajectories of that core, possibly the same mark.
   Otherwise a discrepant mark survives forever forward, contradicting
   stabilization, or persists backward to the original seed, contradicting
   stabilization on its support. Both contact times can be forced arbitrarily
   far out. Reversal here shifts the reversed ant onto the preceding cell
   and leaves the board unchanged.
4. If one trajectory escapes in both coordinates, its remote blocker needs
   two distinct partners, so m+3 ≤ k. If both trajectories escape and have
   disjoint eventual x- and y-projections, m+4 ≤ k. This last case applies
   to the empty core by the known opposite blank highways. It rules out
   k ≤ 2 outright; for k = 3 only a singleton core remains.
5. A singleton obstacle off either blank trace gives immediate one-sided
   escape. The common hits form a finite set by eventual separation.
   Translation and rotation normalize the pose, and reversal pairs the
   common hits by the half-turn about the incoming edge midpoint. Only
   one representative of each pair needs a forward escape test.

## Checking and scope

Run `bash artifact/dot-2026-12-12-low-black/check.sh` from the release root
with Lean 4.36.0 and the sibling `dot-2026-12-12-board-trace` packet present.
The check uses small release dependencies and runs the axiom audit.
`eventual_four_of_single` also accepts the exact statement of the release's
`singleBlackAt_standard` as a parameter. In an environment with
`SingleBlackTheorem` and `LowFloor` built, the intended application is:

```lean
import SingleBlackTheorem
import LowFloor

namespace LangtonsAnt.LowBlack
example {s : State} (hf : FiniteSupport s.board) : Floor s 4 :=
  eventual_four_of_single hf singleBlackAt_standard
end LangtonsAnt.LowBlack
```

This optional application is not part of this lightweight check: the
large single-cell certificate dependency tree is **not** rebuilt here.
Neither a uniform cutoff, divergence of black count, nor the global
highway conjecture follows from the checked floor of three.
