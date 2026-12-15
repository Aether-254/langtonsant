# Exact pair occupation, with spatially sensitive offsets

Entry point: `import Duo`, namespace `LangtonsAnt.RangePower.Root.Duo`.
Use Lean 4.36.0, Python 3 and compiled `AdaptiveCheck`, `PhaseFloor`
and all their dependencies on an absolute colon-separated LEAN_PATH.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

A window comprises n queries at times T through T+n−1. Its terminal
position at T+n is not an additional query. V counts times in one fixed
pair, with a shared site counted just once. The pair may be chosen
after observing the window but cannot change inside it. Upper bounds
allow arbitrary boards, starts and headings.

## Exact affine intercepts

For natural a,b,K with **5a ≤ 24b**, the universal inequality
a V ≤ b n + K holds iff K is at least the maximum of zero and the
listed values:

| Allowed pairs | Values |
| --- | --- |
| Any (`exact_pair`) | 2a−2b, 6a−10b, 10a−22b, 16a−50b |
| Not sharing an edge (`exact_off`) | a−b, 3a−5b, 9a−23b, 10a−27b |
| Differing by at least two on some coordinate (`exact_far`) | a−b, 2a−4b, 10a−36b |

In particular the three optimal offsets at a=24,b=5 are **134,
105 and 60**, respectively. Optimality is for each whole class,
not a claim of the same value at every fixed displacement. Even
when restricting to finite initial boards and the north-facing origin,
the same maxima hold with the following second-site choices:

* horizontal neighbors (east or west) for unrestricted pairs;
* just (1,−1) for non-edge pairs;
* just (2,−1) for the separated class.

See `exact_side`, `exact_diag` and `exact_knight`.
The unrestricted upper theorem handles any list of length at most
two, including repetitions and empty lists. The strict uniform
improvement resulting from the bounded intercept is stated separately
in `strict_uniform`. No optimal asymptotic slope is asserted.

## Exact prefix horizons

For **5L < 24c**, `profile_exact` asks for c k ≤ L V(k) at every
prefix k ≤ n, for some board and a single fixed pair.
It is possible exactly through n=floor(L J / c). For L>0 take the
first applicable row (J=1 for L=0):

| c/L at most | J |
| --- | ---: |
| 11/52 | 30 |
| 19/88 | 27 |
| 5/22 | 24 |
| 13/56 | 20 |
| 1/4 | 17 |
| 13/48 | 15 |
| 9/32 | 13 |
| 11/36 | 12 |
| 5/16 | 11 |
| 3/8 | 10 |
| 6/13 | 7 |
| 1/2 | 6 |
| 1 | 2 |
| otherwise | 1 |

Thus the last possible n is 68 at 1/4, 108 at 2/9 and 142 at
21/100. At the endpoint 5/24 the **strict** condition
5k < 24 V(k) for every positive k≤n is possible exactly through
n=143 (`exact_peak`). This is not the weak endpoint deadline.
All these horizons are attained by finite canonical boards with a
horizontal neighbor as the second site.

## Retrospective patches

Equal coordinate-parity sites incur the small tariff. All their hits
are in one time class modulo four. Trimming the empty ends removes
three ambient queries from the cost: 24 V ≤ 20 F + 45 with F the
actual number of queries of that class (`same_class`).
For any list of m sites let E count query times outside. Then
`escape` gives

    (12−m) max(n−48,0) ≤ 24 E

using natural subtraction. In particular m≤11 gives n≤24 E+48,
m≤10 gives n≤12 E+48 and m≤9 gives n≤8 E+48.
These escape rates and their additive errors are not claimed sharp.

## Proof and replay

Translate and rotate the initial hit to a north-facing origin; a
reflection combined with color complementation makes it white. The
latter step need not preserve finite support, so upper bounds use
arbitrary boards. Pending the second site's first encounter, the
online scan counts only the origin. At each step it tries committing
to the current position and also checks postponement. Once committed
it uses the alternating-axis lower bound on the time to either
target. Neither an a priori target radius nor a board cutoff is needed.

Along each surviving path store the maximum of floor(244530 T/V)
over the relevant prefixes. Passing the threshold requires c times
that grade to be at most L·244530. The scan checks the attained grade
table, a cap of 30 visits, and the applicable piecewise affine lines.
Removing a nonpositive prefix at 5/24 pays for that prefix at every
listed slope. On strict positive prefixes a slight rational lift
brings the endpoint under the profile theorem.

The untrusted splitter `dual.py` regenerates fourteen batches and
one final merge. There are 467,395 search nodes, 441 kernel-reduced
leaves and 914 checked joins. The checker verifies both color branches
or the forced color, as well as the optional target commitment.
A separate replay uses direct ant steps from explicit finite black
lists for all lower bounds. Regeneration hashes and the audit are
compared on replay.
