# Discovery pressure with sparse black first visits

Import `BasinSprayWindows`, namespace `LangtonsAnt.Basin.Spray`.
Dependencies: `BasinBoxes`, `BasinReach`, `BasinGrowth`, `BasinSurvey`.
There is no restriction on the original support.

## Any window

For times i through i+n−1, let V count distinct query sites in the
window and C count the ones black **at time i**, each once. Let D be
the maximum absolute coordinate change between i and i+n. Then
`window` proves

    6 max(0,D−9) ≤ V + 36 C.

Both discovery lists restart at i. In particular, unqueried initial
black sites do not contribute; neither do repeated black reads. The
underlying `footprint` result also allows any covering lists,
including lists with repetitions.

Rotate the direction of greatest progress to east. The charged
columns are x(i)+1 through x(i+n)−9, inclusive. For one such X, let r
be the first arrival at X+9 relative to the window origin. A spoiler
(`Taint`) is a site queried strictly before r at a column in
[X,X+8] that was black at window start. In its absence, replacing
the entire right half-plane by white preserves positions through r;
the six-height theorem applies. Otherwise this cut still costs two
actual sites by axis alternation. One initially black discovery can
spoil at most nine column starts and is therefore issued 4·9 tokens.

## Any translating background

Suppose a trajectory physically translates from T, period P>0, drift
v. Put M=max(|vₓ|,|vᵧ|). Let K and C be the steady P-step gains in
the counts of distinct sites and initially black distinct sites,
this time measured from the original start. Then `limit` proves

    6 M ≤ K + 4 min(9,M) C.

`black_growth` identifies C with the number of rank-zero phases
whose read is black in the normalized period at T. The full-drift
rank-zero count is K. The distinct-site clock uses the same prefix
convention as the earlier Basin and Survey results. The argument
selects a late physical cut for each column residue, assigns black
spoilers to actual dark rank-zero representatives, and issues each
one at most one token per cyclic residue, even for M<9.
`finite_classes` gives C=0 on finite-support boards. No converse
about the initial support is asserted.

Use `bash check.sh --direct` with prebuilt imports on LEAN_PATH, or
`bash check.sh` in a checkout exposing them to Lake.
