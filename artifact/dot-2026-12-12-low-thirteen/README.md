# Thirteen black cells, eventually

Run `bash artifact/dot-2026-12-12-low-thirteen/check.sh` with Lean
4.36.0. The script builds only the five specified Lake roots, then
compiles sibling lemmas, these six modules and their axiom audit in a
fresh directory with one Lean thread.

## What is proved

- `LangtonsAnt.LowBlack.eventual_thirteen s : Floor s 13` for **every**
  initial state. Every sufficiently late board has at least thirteen
  black cells. This is pointwise, not an average or density statement.
- `Cluster.empty_fourteen`: a cofinal cluster with finite seed and no
  persistent marks costs at least fourteen cells. Consequently
  `Cluster.thirteen_singleton` forces exactly one persistent mark for
  any putative cluster capped at thirteen.

The argument does **not** establish thirteen outside every prescribed
finite set. The earlier twelve-cell bound still applies there. Neither
the cap-thirteen singleton case, pointwise divergence nor universal
highway formation is settled here.

## Why a three-by-three perturbation suffices

An empty persistent core gives two long blank comparisons, one forward
and one backward from the chosen snapshot. Frame the reverse comparison
as the standard blank ant at the origin, facing north. Its first black
obstacle is far southwest. The forward comparison is exactly the blank
ant at (0,−1) facing south and supplies a far northeast mark.

On each axis, the last three lines at the negative end cost at least
six marks, and the far positive end costs another six. An occupied
remote line between them would need two more marks by stripe balance.
At a cap of thirteen, any remote mark on the negative side must
therefore be in one of its outermost three lines. In particular the
southwest contact belongs to a 3×3 square at the corner of the
bounding rectangle, and all other cells in the nearby 16×16 crop
start white. Trace-hull domination forbids crossing the south or west
edge before the reverse orbit gets back to its prescribed endpoint.

## Finite check

The 104-step blank block has coordinate minima (−4,−8) relative to
its entry. Choose the first whole block whose minima permit contact
with the corner. In crop coordinates its entry is (6,10). The lower
corner c has both coordinates in 0..4 and at least one coordinate in
0..1: sixteen possibilities.

Four periods earlier the translated standard seed is at (14,18).
The certified half-plane x+y ≤ 32 covers every cell in the fixed
16×16 crop. The kernel checks a 416-step stencil computed from that
seed. The subsequent decision tree reads the stencil outside the
perturbed 3×3 corner, branches only on first reads of unknown corner
cells and records every flip. For each permitted c the run crosses
the lower or left wall in at most 268 steps. Exiting the upper or
right side of the crop counts as a failed check, not an escape.
Distance to the prescribed endpoint supplies the full time budget.

The checker is justified by induction and evaluated with
`decide +kernel`; no native reduction oracle or external simulation
supplies a proof premise.
