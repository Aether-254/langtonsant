# Adaptive finite patches: deciding any proposed affine bound

Use `import AdaptiveCheck`. The namespace is
`LangtonsAnt.RangePower.Root.Adaptive`. All parameters below are naturals;
**b must be positive** in the decision and strict-gap theorems.

For a window of n queries let V be the number, with multiplicity, whose
site belongs to a list A with at most m entries. It is permissible to
choose A after observing the entire window, and to choose a different list
for every window. Within a window the same A is used for all queries;
it cannot follow the head. Duplicating an entry does not double-count
a query. The terminal pose does not add a query. Arbitrary initial
boards are allowed, including infinitely supported boards. To start at
a later time use the ant state at that time.

## Exact decision

`check m a b K` is an executable Boolean. It returns true **if and only if**

    a·V ≤ b·n + K

holds for every board, window length and allowed list (`check_iff`,
`validDec`). This also decides each prescribed rational slope and rational
nonnegative offset after clearing denominators. For example:

    #eval check 1 1 1 0  -- true
    #eval check 1 2 1 0  -- false

The finite bound can be enormous. Decidability is not an assertion of
practical runtime. A failed check has a witness facing north at the
origin, with both its black support and its patch contained in the
actual query list (`witness_iff`). Finite starting boards suffice
(`finite_iff`).

## Constants and proof

Take d = floor(K/b)+1, k = floor(max(m−1,0)/2), r = m−2k and

    E(0) = r,  E(i+1) = 2 + 3^d E(i),
    C = m + 2·3^floor(d/2) E(k),
    N = floor(max(aC−K,0)/b).

If every d-query block meets A then V ≤ C (`Meets.bound`). In fact

    C + 2·3^floor(d/2) ≤ m + 6·3^(kd + floor(d/2)).

For a site p let j be the smaller of the numbers of entries strictly
above and strictly below its x+y level. Consecutive patch hits have
diagonal heights differing by at most d. Between the first and last
hits of p, all queries are within floor(d/2) steps of a patch hit.
Applying the diagonal port bound on the less crowded side therefore
bounds visits to p by 2·3^(jd + floor(d/2))+1. Removing two opposite
extreme entries increases the exponent needed for the remaining
patch by at most one multiple of d when the entries are restored.
This gives the recurrence for E, including ties.

A d-block missing A lets us cut a window into two shorter ones. Its
slack bd pays for the second intercept K. In the absence of a missing
block any violation needs length at most N. Thus it suffices to check
all prefixes up to N (`short_iff`). Normalize the pose and patch
together. The search branches on a site's color only at its first read
and chooses the patch from the positions already queried. Restoring
the initial board of a completed branch proves the converse.

## Strict slope improvement

Set Q = aC + (bd−K). Every valid affine bound above implies

    Q·V ≤ bC·n + bC·d,                            (Valid.strong)
    2Q·(aV) + n ≤ 2Q·(bn)  for n ≥ 2abCd.         (Valid.strict)

For a>0 the new slope bC/Q is strictly below b/a. Conversely, a
uniform strict asymptotic margin implies some bounded offset K.
Equivalently, `Uniform m a b` holds iff some check at those m,a,b
accepts (`uniform_iff`). This is not a decision procedure for
nonexistence of such an offset, nor a claim of zero occupation density.

## Replay

Use Lean 4.36.0 with compiled `GapAffine`, `PhaseMass`, `RootSearch`
and their dependencies in an absolute colon-separated search path.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script rebuilds eleven modules with warnings fatal, tests the
entry-point types and compares 43 axiom reports.
