# Multiscale hot profiles and the distinct range

Let T count distinct sites queried at times u,…,u+n−1. All initial
boards are allowed, including infinite backgrounds. Write m = ⌊log₂ n⌋
and q = ⌊log₂ m⌋, using zero for the logarithm of zero.

Namespace `LangtonsAnt.RangePower.Profile`, entry `ProfileGain.lean`.
For every natural k:

* `scaled_window`: if (k+3)² ≤ q, then **m·2^k ≤ 4(q+k+6) T**.
* `gain_window`: if (k+2⌊log₂(k+1)⌋+14)² ≤ q, then **m·2^k ≤ T**.

Both apply to any proposed covering list, with T replaced by its length.
The forms for u=0 and T itself are `scaled` and `gain`.
Thus the first estimate, with k about √q−3, gives an extra factor of
order 2^√q / q beyond m. The exact inequalities are integer statements.
They do not assert polynomial growth in n, positive speed, or transience.

The following estimate holds at **every** horizon. With B = 32(T+1)
and W = 2^(k(k+1)), each site is queried at most

    B^(⌊2T / 2^k⌋ + 1 + W)

times (`occupation`). Multiplying by T gives `duration`. Unlike the
earlier monotone-chain packing proof, this argument tracks how entire
horizontal components split.

## Proof outline

### From currents to nested level sets

Write V(x,y) for the query count in a fixed time window. If V(x,y) > BK
for K ≥ 1, move east to the first cell of that row with at most K
queries. Its distance is at most T. The integrated current estimate
would bound V(x,y) by BK if all cells just north of the intervening run
had at most K queries. Thus one has more than K, and the entire row
segment leading to it also has more than K. Reflection and axis exchange
give the other directions (`ProfileBeam`).

For a lower cutoff y define U_y(x) as the largest positive i up to a
chosen ceiling H such that V(x,z) > B^i somewhere at z ≥ y, or zero if
none exists. Put U = U_y and V' = U_(y+1). Then:

1. V' ≤ U, with a strict drop only at a queried site (x,y).
2. Both functions are 1-Lipschitz in x. The analogous vertical run
   provides a witness on each adjacent column at or above y.
3. If U(x) ≥ b+1, there are p ≤ x ≤ q with V'(p), V'(q) ≥ b and
   U ≥ b on [p,q]. This is immediate if the original witness was already
   above y; otherwise use the row estimate on both sides.

These facts are formalized by `apex_fall` and `drop_site`. The letter
V' here denotes the next profile, not a query count.

### Capped component sums and deep splits

At each level a ≥ 1, consider runs of columns with U ≥ a. Let
W_0 = 1, W_(j+1) = 4^(j+1) W_j. Thus W_j = 2^(j(j+1)).
A run of length r carries credit

    C_0(r) = min(r,1)
    C_(j+1)(r) = 4^(j+1) C_j(r) + 2^j min(r,W_(j+1)).

Its cap is 2^j W_j, attained whenever r ≥ W_j. Capped lengths count
the first W_j sites after a gap. Deleting sites cannot unmark survivors.

If a deleted x in an old run at level a has U(x) ≥ a+W_j+1,
property 3 supplies witnesses on both sides where V' ≥ a+W_j.
The slope bound supplies W_j surviving sites on each side, in separate
pieces of the old run. Their preceding-scale credits alone, multiplied
by 4^(j+1), already pay the entire new-scale cap. This is a deep split.

Otherwise each deletion is shallow: a ≤ U(x) ≤ a+W_j. At a fixed drop
site, this new-scale term costs at most 2^j(W_j+1) over all levels.
The previous debt is multiplied by 4^(j+1). Starting at cost one on the
first scale, the full debt per site stays at most 2W_k. See `transfer`
and `debt_levels`.

### Telescope

A query count above B^(h+W_k) gives an initial profile of height at
least h+W_k. By the slope bound this saturates the cap on each of the
first h levels. The profile is zero above the last occupied row.
Telescoping the level sums costs at most 2W_k times the number of
distinct queries. Cancelling W_k yields h·2^k ≤ 2T (`many`).
The final two modules choose h and k and absorb the integer prefactors.

## Replay

Supply an absolute colon-separated path containing compiled `PowerRange`
and its transitive dependencies under Lean 4.36.0.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Nine modules are rebuilt in a fresh directory with warnings fatal.
All 64 public theorem reports must match `axioms.txt` exactly.
