# Tilted-strip obstruction via parity-locked fresh windows

Let a,b be positive integers, d = max(a,b), e = min(a,b), c = d−e
and g = gcd(2d,c). If an ordinary finite-support ant eventually stays
in **any** band B ≤ a x + b y ≤ B+W, then

    W + 10c + g ≥ 12d.

This includes a=b, where it gives W ≥ 10a. For a≠b it implies

    W ≥ d + 11e > 12e.

No period, speed, sign of escape, reduced slope or initial heading is
assumed. All widths here are differences of levels, not numbers of
levels. In particular the statement is invariant under rescaling the
integer normal and does not use Euclidean perpendicular width.

## Results (namespace LangtonsAnt.Oblique)

* `Tube.lower` is the gcd form. `Tube.unequal_width` gives the strict
  obstruction. `Tube.collapse_twelve` forces a=b whenever W ≤ 12e and
  exhibits the actual diagonal band of span twelve for the same tail,
  with lower level floor(B/a). The separate diagonal classification can
  be applied directly to this output.
* `consistent_lower` requires only a consistent word with a tangent
  translation and a first-period projection bound. The word need not
  be primitive.
* `Test.anyUnequal_twelve` and `Test.unequalWords_twelve` prove that all
  the unequal-normal tests at H ≤ 12 are negative and their lists
  empty. These statements are proved symbolically, not by unfolding
  the huge period bounds. `Test.checked_above_twelve` removes those
  cases from the separated reduction of the highway conjecture. No
  claim is made about all larger widths or arbitrary confinement.

## Proof

Choose escape toward the southeast by a half turn if necessary.
For a≤b write u=x, h=x+y. For a>b write u=−y, h=−x−y and negate
the band. In both cases the level is d h−c u and the advance u is
unbounded. The latter uses only the escape dichotomy for bounded
comparable diameter and elementary geometry.

Slide the fresh interval X−2 ≤ u ≤ X+8 until the excluded corner
d(B₀−1)−c(X−2) lies in [L−g,L), where L is the transformed lower
bound and B₀ has the vertical-arrival parity. This is possible
arbitrarily far ahead by Bézout, with coefficient **2d** because of
the parity condition. If W+10c+g < 12d, all visited points in the
interval have B₀ ≤ h ≤ B₀+10. Both extremes are impossible at a
white first visit with vertical incoming axis: north turns east,
south turns west. One halo column covers the required adjacent
positions, including the source of an entry. Only the first arrival
in the target column matters.

This leaves an eight-column barrier of span eight. The east-facing
view uses the existing BP161 certificate. In the south-facing view
reflection across the antidiagonal reverses chirality; complementing
all colors restores the rule, so this view has an initially **black**
window. The new 2,694-mask certificate in `TiltMask` checks closure
from that initial mask under every legal re-entry. The local induction
in `TiltBarrier` does not require any bounds during excursions farther
west. No future confinement to a fixed diagonal strip is assumed.

## Reproduction

Run `bash artifact/dot-2026-12-12-tilt/check.sh` with Lean 4.36.0.
The script builds only the required root modules, then checks the
strip, effective, oblique and shapes dependencies, the older barrier
and wedge files, and all proofs here in a temporary directory. It
compares 21 axiom reports to `axioms.txt`. These use only subsets of
propext, Classical.choice and Quot.sound. The optional generator
`python3 tilt_mask.py` regenerates `TiltMask.lean`; its masks are
not trusted. Verify integrity here with
`sha256sum -c SHA256SUMS.txt`.
