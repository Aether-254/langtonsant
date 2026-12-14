# Exact standard phase recovery from 46 enclosure bits

Import `RecordThreshold`; namespace
`LangtonsAnt.FinitePassage.Span.Sync`. Run
`bash check.sh "$LEAN_PATH"` in Lean 4.36.0 with an absolute search
path containing `RecordCanonical`, `RecordFactor`, and dependencies.

For `StandardHighwayFrom s T v` and any fixed finite initial box:

* `reconstruct`: after some time N, `decode` on the n consecutive
  record bits starting at t≥N returns (t−T) mod 104 for every n≥46.
  The bit at departure t states whether arrival t+1 enlarges the box.
* `sharp`: no decoder has that property for n<46. Phases 48 and
  49 both begin with at least 45 zeroes and occur arbitrarily late.
* `saturation`: on some fixed suffix, the number of distinct n-bit
  factors is 104 exactly for n≥46, and at most 103 otherwise.
  `all_phases_iff` gives the corresponding every-suffix criterion.

The decoder packs the first 46 bits, earliest bit least significant.
It uses that integer modulo 293 as a table address; all 104 round
trips are checked in the kernel. To reproduce the inverse table:

    marks = sum(1 << j for j in (4,37,47,94,108,141,151,198))
    table = 0
    for t in range(104):
        key = (marks >> t) % (1 << 46)
        table |= t << (7 * (key % 293))

Decoding an arbitrary 46-bit string is not a test for standardness.
The tail hypothesis and sufficiently late start are essential.
