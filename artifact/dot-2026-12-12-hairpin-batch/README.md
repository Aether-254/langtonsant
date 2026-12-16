# Sharp fixed-probe cost versus adaptive timing

In `LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch` we
consider only the same fixed-M family 33+2k ≤ M as `HairpinProbe`,
with common physical onset T = 21+4k. The ordinary endpoints are
unlabelled by their times. Poses, counts and boxes at the two ends
are fixed across the family.

## A nonadaptive list of b bits gives at most b+1 classes

Each `Cell` is an endpoint selector and a point. `Feasible V M b E`
requires a single fixed list of at most b such point probes, visible
in V, and an arbitrary natural estimate depending only on their
Boolean answers. E is a natural absolute error allowance. The list
may include repeats and read from both boards.

`classes` bounds the number of distinct transcripts on **any**
selection of valid indices. The proof is geometric, even with no
visibility constraint. `path_iff` computes ribbon values on the
moving diagonals; `padding` adds the changing stock. By
`stencil_match` and `Cell.matching`, every resulting single-cell
answer is determined by just one threshold or one singleton test
(including complemented and constant responses).

`bucket_cut` groups all thresholds first by number passed. Each
singleton probe adds at most its own exception class. The tags in
`tag_sound` therefore have at most b+1 codes, without assuming
contiguity of the remaining classes. `capacity` uses a spaced set
of test indices whose acceptable reports cannot overlap.

## Exact cost

Use natural subtraction and floor division. Write

    N = (M−31)/2,    u = (M−33)/2,    c = E/2+1.

For the W-layer four-edge display put d = W−5, and for the
`Visible H` display put d = max(0,H−2). The exact condition and
the optimal worst-case absolute error on this family are

    2·(u−d) ≤ E  and  N ≤ (b+1)·c,
    E_min = 2·max(u−d, u/(b+1)).

See `feasible_iff`, `minimax`, `shell_iff` and `shell_minimax`.
If all points are allowed only the second condition is needed.
The matching upper bound `ray_optimal` uses a fixed list drawn only
from terminal ray samples (−6−i,2+i) for i < d. Consecutive blocks
are split from the right, keeping the invisible suffix together.

Thus the capacity factor is **b+1** here, compared with **2^b** for
adaptive probes. `powers` gives explicit M = 31 + 2·2^b and W = 2^b+4:
on this same display b adaptive probes suffice for exact recovery
but a fixed list succeeds exactly when its budget is at least
2^b−1. These costs concern this construction, not arbitrary boards
with the same count.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`HairpinProbe` and its dependencies. The script rebuilds both
modules and compares all 37 theorem axiom reports exactly.
