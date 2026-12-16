# Sharp-sided bracketing of future-active ink in a translating phase

Work in `LangtonsAnt.Bilateral.Active`. Suppose s translates with
positive period P and displacement v from time T. At any chosen n ≥ T
work in the ordinary state r = run s n. The future-active marks are
the p black in r that are queried at some k ≥ 0 from r. In particular
a black head counts. Write q(i) for the position at time i from r.

## Two-sided segment

For every such p on a finite starting board, `finite_late` gives
indices i,j **strictly below P** and nonnegative integers k,l with

    q(i) + k v = p,     p + (l+1) v = q(j).

The second shift is **positive**. Thus both p and p+v lie on the
same integral drift segment and in the convex hull of the P departure
sites, even if p is first queried at a block boundary. This holds
for either sign of either drift component. `Bracket.half_plane`
transfers any integral linear upper bound to both sites.

The statement refines the weak bracketing from the earlier InkHull
result **for a phase that is already translating**. It does not
strengthen the assertion there for a transient mark before T.
Unused black sites are unconstrained. The internal assumption
`Supply` requires only finitely many currently active black sites,
not finitely many black sites altogether.

## Explicit costs

For x and y separately, with h = q(0),

    4 |p.x − h.x| + 2 |v.x| ≤ P,
    4 |p.y − h.y| + 2 |v.y| ≤ P.

For either signed diagonal f(x,y) = x+y or x−y,

    2 |f(p) − f(h)| + |f(v)| ≤ P.

In particular `all_late` bounds the entire active support at every
such time by Chebyshev radius floor((P − 2 min(|v.x|, |v.y|))/4).
These are upper bounds, not claimed optimal over realizable periods.

`moves` transports active ink exactly to the next phase. If no
positive translate p+l v lay in the first block, all would already
be active now: no intervening visit could change them. Nonzero drift
and finite supply rule this out. The bounds then charge the two
arcs of a period using `Gauge`: each move costs one up to a change of
direction potential, which cancels over the period. The alternating
axis corrects the factor of two in the coordinate estimates.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`BilateralDebit` and its dependencies. Both local modules are rebuilt
and all 32 theorem axiom reports compared exactly.
