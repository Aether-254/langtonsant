# Sharp additive ink and radius for a two-sided standard orbit

Work in `LangtonsAnt.Bilateral.Trim.Sharp`. Both directions start at
the same instant, one from s and the other from `reverseC s`. The
latter flips the current square. Let a,b be canonical phase-zero times
on these two sides; put N = max(a,b). No relation between the two
drifts is assumed.

## The joint upper bound

For **arbitrary** starting boards, including infinite ones, `fit`
shows that the least board reproducing both complete paths has at most

    a + b + 27 black sites

inside centered Chebyshev radius

    max(6, ceil(N/2) + 4).

Here and below a and b are ordinary nonnegative time indices, not
necessarily the first physically periodic instants. The replacement
fixes the entire position and heading sequences at all instants in
one absolute frame; the initial boards need not agree elsewhere.

## Sharpness

For nonnegative constants M,R and the **additive** uniform profile

    ink ≤ a + b + M,   radius ≤ floor(N/2) + R,

`uniform` proves existence of a replacement for every such input iff

    M ≥ 27 and R ≥ 6.

`least_uniform` gives exactly the same iff when restricted to finite
starting boards with a,b the **least** canonical times. In both
formulations one replacement must meet both budgets. They are caps,
not prescribed exact numbers. No optimality is claimed for the
stronger piecewise radius envelope at each N or for asymptotic slopes.

The lower bounds use the previously catalogued simultaneous pair
(0,103). Its least canonical times are exactly a=0,b=1; its two
physical clocks are already zero. Every replacement preserving both
paths from that start needs at least 28 black sites and radius at
least 6, even if unused ink is allowed.

## Accounting

The general erasure result gave a+b+32 by two masks of size 16.
Here `back` uses the universal two-step rewind on each arm. The last
two masks have sizes 14 and 15 and centered radii at most 5. At an
endpoint with a available steps, the prefix plus mask therefore
costs a+16−2 min(a,2), and similarly for b. Once N>2, either the
two savings total at least six, or the reverse-arm list contains a
copy of the common head that can be removed. The ordinary arm alone
covers any black there. For N≤2 both phases are immediate and the
archived simultaneous catalogue gives the required remaining case.
This is not a new enumeration of orbits.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`BilateralTrim`, `BilateralElbow` and their dependencies. Both local
modules are rebuilt and all 30 theorem axiom reports compared exactly.
