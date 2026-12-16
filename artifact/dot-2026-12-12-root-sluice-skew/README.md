# Startup width law and sharp partial delays in the black event budget

Import `QuietSkew` and open
`LangtonsAnt.BlackCountBound.Sluice.Skew`. With Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietStart` and its transitive dependencies. The script builds
fresh copies and compares all theorem axiom reports. Verify the
sources with `sha256sum -c SHA256SUMS.txt`.

## Width law before as well as after startup

Let r=W mod 4 and V=W−r. Let P(W,a)=`Start.peak W a` be the
longest possible quiet interval starting exactly at a, and Q(W)
the full-history maximum. Quiet means no black miss or black
eviction during the n transitions [a,a+n); these have n+1
snapshots. For every a≥0, including a<V, `rounded` gives

    P(W,a) = P(V,a) + r.

Thus `plateau` gives P(W,a)=Q(W) already at all a≥V, and
`same_credit` shows Q(W)−P(W,a)=Q(V)−P(V,a). No minimality of
the plateau onset V is claimed. Q(0)=P(0,a)=0 are coding
conventions, NOT zero-width cache theorems. In particular
P(W,a)=W for widths 1, 2 and 3.

Return gaps are multiples of four. Miss timestamps at widths
V>0 and V+r coincide; eviction timestamps increase by r even
during startup, where neither cache can evict at corresponding
early timestamps. Trimming the wider interval gives the upper
bound. For the reverse bound at a≤V a covered maximizer for V
stays quiet for r extra transitions at V+r: all black sites at
a are recent and no eviction is possible during the initial
r transitions. Monotonicity in a and the full-width upper bound
then handle a>V. For V=0 the proof uses the shallow pair identity.

## Exact prices for partial shifts

Assume W>0. Let p,h be natural numbers with p+h≤r. Count black
misses M over [a,a+n), but black evictions E over [a+p,a+p+n).
Define the bill as M+E. This uses p later transitions when p>0;
only p=0 counts both streams on precisely the original window.
For p<W, `reduce` identifies this bill with the ordinary black
event count at width W−p; for p=W it equals n. The greatest n
with zero bill at a is P(W,a)−p (`threshold`).

Write D=Q(W)+1−(p+h), always positive. For natural credit c and
positive denominator d the estimate is

    floor(max(0,n+c−h)/d) ≤ M+E.

Addition precedes the saturating subtraction. The quantifiers are:

* `all_optimal`: for every a, board and n iff D+c≤d.
* `optimal`: fixing a, for d≥D the estimate holds for all boards
  and n iff c+P(W,a)<d+p+h. No classification for d<D at an
  individual early a is claimed.
* `exact_credit`: at d=D the largest fixed-start c equals
  Q(W)−P(W,a), independently of p and h.
* `all_finite` and `finite_optimal`: the same tests remain exact
  even if restricted to finite seeds with at most a initial
  black sites, all queried during the first a transitions.

At p+h=r the price D is Q(V)+1. Thus full delay (p=r,h=0) and
the same-window estimate (p=0,h=r) admit the same optimal
denominator and startup credit, with the stated differences in
windows and numerator. The one-step erosion of D for each unit
of either budget is exact for the all-start statement.
