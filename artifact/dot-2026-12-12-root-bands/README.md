# Total patch time with no linear prefactor

In `LangtonsAnt.RangePower.Root.Cone.Bands`, fix an arbitrary window
of n queries and any list A of m sites. The list can have repetitions
and can be chosen after seeing the trajectory. The board and starting
pose are arbitrary. Count times, not distinct sites, unless explicitly
stated otherwise.

## Rim-only estimate

Let I count queries in A. Suppose each exterior site sharing an edge
with A has at most K queries. K can be zero. No condition is imposed
on any other exterior site. Define c = floor((m−1)/4), b =
floor((m−1)/2) mod 2, with natural subtraction, and let S be 112
if b = 0 and 144 otherwise. Then `uniform` gives

    I ≤ S (2K+1) 2^c.

In particular there is no multiplicative m. The pointwise ConeCloud
tariff alone would cost up to m times that pointwise bound. A sharper
finite estimate, `whole`, uses the same factor F as ConeCloud:

    F = max(1 + b (2^(c+1) − 1), 1 + (b+2) (2^c − 1))
    B = 2m F                                          if m < 13
    B = min(2m F, 32F + 48·2^c − 16(m+8))             otherwise
    I ≤ m + (2K+1) B.

## Distinct range and time outside

Set H(m) = min(m+B, S·2^c). All consecutive windows needing at most
m sites have length at most H(m). In particular, if T sites are
queried in the window (`distinct`),

    n ≤ H(T),       4 floor(log₂ n) ≤ T + 25.

This explicit all-horizons estimate complements, not replaces, the
earlier asymptotically superlogarithmic bound. The terminal site alone
is not counted. The logarithm of zero is taken as zero.

For **every** list of at most m sites, writing E for the number of
queries outside it, `escape_le` and `floor` give

    n + 1 ≤ (H(m)+1) (E+1),    or equivalently    floor(n/(H(m)+1)) ≤ E.

This follows by restarting after an exterior query. There is no rim
assumption here. For m=20, n ≤ 1813 E + 1812, improving the earlier
two-site peel bound 2n ≤ 8100(E+4)+323. For m=40, H=72936; for m=100,
H=2415917412. Other methods can still be tighter at small m. No
optimality of these constants or positive speed is claimed.

## Proof idea

At level h retain sites with at least 2h list entries strictly above
and 2h strictly below. There are at most r = m−4h such entries.
For a site that drops out on passing to level h+1, choose the nearer
horizontal edge and the cheaper of its two strict quadrants. Then the
strict count d is at most h, and 2d plus the ray count is at most
m−2h−1. This gives an individual charge of 1 + 4r(2K+1)·2^h when
r ≥ 3, which can also be clipped at the uniform pointwise tariff.

Many sites can drop out at once if rows are tied. Pad each level's
time count by paying for all unused slots at its current clipped
charge. The charge increases going inward when r ≥ 8, so at most four
charges are lost per layer. The reserve 16(r+8)(2K+1)·2^h absorbs
the nonconstant part of all four. Stop with 13–16 slots and settle
them directly. This controls the sum even for highly uneven rows.

## Replay

Use Lean 4.36.0 and compiled `ConeCloud`, `PhaseMass` and their
dependencies.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Seven strict modules rebuild and all 36 public theorem reports must match.
