# One Hamming code for a bracket of any length

Import `QuietHueBallot`, namespace
`LangtonsAnt.BlackCountBound.Sluice.HueBallot`. Use Lean 4.36.0:
`bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietHueEight` and its transitive dependencies. This builds all
sources in a fresh directory and compares the public axiom audit.
Verify input files with `sha256sum -c SHA256SUMS.txt`.

## Observation model

The reference is the ant's board at time zero, with no finite-support
assumption. At snapshot i sort all sites differing from the reference
by their ordered pair of x/y parities ("hue") and count each of the
four classes. We want the total Hamming counts at **every** snapshot
i in [a,a+n], including both endpoints. Queries occur at times
[a,a+n), so the bracket has n transitions and n+1 snapshots.

Inputs are the four counts at each endpoint A,B, times a,n,i and the
clock origin o: two coordinate parity bits and the vertical-axis bit
at time zero. No positions, endpoint headings or colorings are given
to the decoder. The encoder supplies **one auxiliary symbol** for the
entire bracket, not one per i. The previously checked short-bracket
lower bounds are independent of this construction.

## The product budget

For each hue C, m = `slots o a n C` counts its clock slots. It is
either floor(n/4) or ceiling(n/4); the four m's sum to n.
Compute w(x,y,m) = `ways x y m` by the nonnegative-walk recurrence:

* w(x,y,0) = 1 if x=y, 0 otherwise;
* w(x,y,m+1) = w(x+1,y,m) + (if x=0 then 0 else w(x−1,y,m)).

`budget o A B a n` is the product of w(A(C),B(C),m) over the four
hues. `bill` splits this budget into consecutive subranges for the
two possible first signs. An upward step comes before a downward
step, and a decrease is disallowed at zero. `encode` and `read`
rank and unrank by these splits. The code is a natural number in
[0,budget); `answer` sums the four decoded counts.

## Exact relaxation versus physical upper bound

In the **relaxed model** only the current clock hue changes by ±1 at
each transition, keeping all counts nonnegative. The two endpoint
vectors are prescribed. `fits` and `recovers` encode every such path;
`materialize` proves each in-range code gives a path, and `distinct`
shows even the total traces distinguish all codes. `relaxed_minimum`
proves that any decoder covering all relaxed traces for that fixed
input exists with alphabet K iff budget≤K, including the empty case.
It need not recover the individual hue counts.

For an **actual ant**, `physical` proves these clock rules from the
single-site flip law. `size s a n` is the budget for its observations,
always positive. `range`, `decoding`, `correct` and `exact_code` prove
one common message suffices at arbitrary n, even for infinite boards.
`no_message` specializes to budget one. `capacity` converts any uniform
budget bound to the finite-board decoder model of `QuietHueEight`.

Actual signs also obey geometric and color constraints. We do **not**
claim all relaxed schedules arise physically, that the product is the
minimum physical alphabet, or that a single requested time costs this
much information. No bit rate or runtime guarantee is implicit in
these definitions.
