# A quadratic alphabet saving for uniform Hamming reconstruction

Import `QuietHuePoly`, namespace
`LangtonsAnt.BlackCountBound.Sluice.HuePoly`. With Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietHuePascal` and dependencies. It rebuilds in a fresh directory
and compares public axiom reports. Verify the package using
`sha256sum -c SHA256SUMS.txt`.

## Uniform bound

Use the same fixed-reference decoder as in `QuietHueBallot`. Inputs
are the time-zero coordinate parities and heading axis, the two
endpoint vectors of four counts of sites differing from the board
at time zero, and times a,n,i. The bracket [a,a+n] of snapshots has
n transitions; a single auxiliary symbol is reused at all n+1 times.
No endpoint poses, site lists or colors are supplied.

Let K(n) = `HuePascal.cap n`, the product over the four slot lengths
of the corresponding central binomial coefficients. `smooth` and
`sandwich` are the integral estimates

    (7n+16)² K(n) ≤ 324 · 2ⁿ,
    4 · 2ⁿ ≤ (n+4)² K(n),      (n+2)² K(n) ≤ 7 · 2ⁿ.

Thus K(n) is smaller by a quadratic factor than unrestricted strings
of n update signs. The proof uses center-ratio identities, separate
even/odd bounds and the exact balance of the four clock slots.
It uses no asymptotic formula for factorials.

## Consequences and scope

Set D=floor(log₂(n+2)). `allocation`, `code` and `capacity` give a
uniform allocation of b(n)=n−max(0,2D−3) bits (natural subtraction),
including the shortest brackets. This is an upper bound for every
initial ant board, even infinite. The earlier special decoder for
n≤8 has its own sharper fixed-width theorem.

The lower side above bounds **K(n)**, not the minimum alphabet for
actual ant orbits. K(n) is the exact uniform alphabet in the relaxed
model where the current hue changes by ±1 without crossing below
zero and paths need not be geometrically or chromatically realizable.
`relaxed` and `near` imply any fixed-width code covering all such
counter schedules uses at least max(0,n−2D) bits and the stated
allocation is within three bits of that relaxed optimum. Neither the
lower bound nor this optimality comparison is asserted for physical
ant trajectories. Message length is not a runtime bound.
