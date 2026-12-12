# At least five black cells eventually

`LangtonsAnt.LowBlack.eventual_five (s : State) : Floor s 5` is unconditional:
for every initial state there is a cutoff after which **every** black
support has at least five cells. No growth, periodicity, or escape
assumption on that orbit is needed. The proof uses the certified blank
turn word, not the large single-obstacle certificate family.

## Argument

1. Cofinal snapshots with at most four black cells give a fixed-pose
   cluster. By `Hamming.cluster_four`, this cluster has **empty core**:
   all four black cells must leave every fixed finite region along the
   selected times.
2. Compare a late snapshot with blank, both forward and backward. In
   each direction a black cell must block the comparison trajectory.
   The two blank highways move into opposite diagonal quadrants, so
   choose the snapshot late enough that the blockers straddle the
   initial support and both relevant poses in each coordinate. In the
   backward comparison take the **first** blocker before time zero
   would be reached (`Cluster.first_behind`).
3. The two blocker columns, and separately the two blocker rows, each
   need two marks by the stripe residue. Under the cap of four every
   mark is a rectangle corner. Run backward to the original seed. The
   endpoint heads and all board differences lie in that same rectangle;
   `trace_in_box` confines the complete reverse segment there.
4. But a first black obstacle at that corner cannot keep the reverse ant
   in the rectangle. `guard_check` computes running minima from the
   certified blank turn word for two periods using `decide +kernel`.
   At each phase of the second period, either a previous coordinate is
   strictly smaller, or a black turn leaves the southwest corner to the
   outside. The 104-step translation extends the check to all later
   times (`guard_tail`). The previous-period position fixes which
   rectangle corner is possible, and rotation/translation handle all
   blank poses (`white_guard`). Since the first contact is strictly
   before the segment ends, its outgoing step is still covered by
   confinement. This contradiction excludes the cluster.

The cutoff need not be uniform. This theorem does not imply five cells
escape every finite set, divergence of black count, or a highway for
every seed.

## Check

Run `bash artifact/dot-2026-12-12-low-five/check.sh` from the release
root with Lean 4.36.0. It compiles the necessary sources from the
board-trace, low-black, hamming, hull and hamming-four sibling packets
in a temporary directory, checks this packet and audits its public
theorems. The release's small blank certificate is reused.
