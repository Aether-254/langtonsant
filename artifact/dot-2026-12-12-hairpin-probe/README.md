# Sharp adaptive bit cost of timing a padded hairpin

This result in `LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Probe`
is **only** about the fixed-count family of `HairpinBalance`.
Fix M and let k vary over 33+2k ≤ M. The common physical clock
at the two ends is T = 21+4k. Both endpoint poses, support boxes
and counts M,M+3 are fixed across this family, so a tree may be
selected with these data known.

## What counts as one observation?

`Tree V b` is a deterministic decision tree of depth **at most** b.
At each internal node, it selects either ordinary endpoint (the
start or the state at its own unlabelled time T), and any one point
p allowed by V. It receives the one Boolean board value there. The
two subtrees can differ arbitrarily. Repeated points, early stopping
and off-ray probes are allowed. A leaf reports a natural time t,
not necessarily itself a realizable clock. `Near E k t` means
|t−T| ≤ E for a natural absolute error budget E. There is no source
of timing data or other state-dependent input beyond the probes.

## Exact tradeoff

All divisions of naturals round down and subtraction truncates at
zero. Put

    N = (M−31)/2,    u = (M−33)/2,    c = E/2+1.

N counts the possible k exactly; u is the largest if N > 0. For
the four-edge display `Shell M W` of `HairpinVista`, put d = W−5;
for `Visible H`, d = max(0,H−2) with integer H. More generally use
the explicit hypothesis `Access V M H`. Then `feasible_iff` gives:

    a tree succeeds    iff    2·(u−d) ≤ E  and  N ≤ 2^b · c.

Equivalently, the least attainable worst-case error is

    2 · max(u−d, u / 2^b).

See `minimax` and `shell_minimax`. For exact recovery one needs
both d ≥ u and 2^b ≥ N. If all cells are allowed, only the capacity
condition remains (`unrestricted`, `unrestricted_exact`). Empty and
singleton families cost zero.

The visibility obstruction follows from agreement of both full
displays, with no restriction on the probe order. Independently,
`packing` bounds **any** duplicate-free list of correctly estimated
indices, including noncontiguous transcript classes. A leaf reporting
t can cover only c consecutive candidate indices starting at
max(0,ceil((t−E−21)/4)); the actual list may be sparse. Overlaps
between leaf charges only decrease the possible coverage.

For sharpness `ray_optimal` needs just single cells of the ordinary
terminal board at (−6−i,2+i), i < d. Their answers are i < k.
`binary` splits half-open candidate blocks so that both children fit
the remaining capacity while the possibly indistinguishable suffix
never has to be split. Each leaf returns a midpoint. No analogous
upper bound for arbitrary finite boards is implied.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`HairpinVista` and its dependencies. The script rebuilds both
modules and checks all 24 theorem axiom reports exactly.
