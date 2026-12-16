# Hamming counts from eight endpoint numbers and a conditional bit

Import `QuietHueDecode` and open
`LangtonsAnt.BlackCountBound.Sluice.HueDecode`. With Lean 4.36.0
run `bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietRankFive` and its transitive dependencies. This rebuilds
in a fresh directory and compares all public theorem axiom
reports. Verify sources with `sha256sum -c SHA256SUMS.txt`.

## Interface and convention

The reference is the board at snapshot zero, arbitrary and
possibly infinite. Observe snapshots a and z with a≤z≤a+5.
For any a≤i≤z, `read` returns the four counts of differences
at i, and `answer` their sum (Hamming distance). The decoder
takes only:

* clock origin: the initial pair of coordinate parities (true
  means even) and a Boolean saying whether the initial heading
  is vertical;
* A and B, four nonnegative counts each, indexed by hue (the
  ordered pair of coordinate parities) at a and z respectively;
* times a, z, i; and
* one optional-use Boolean: whether the head at **a** is already
  on a site differing from the time-zero reference.

The same Boolean works throughout the bracket. No positions,
headings at the observed times, site lists, turn colors, or
intermediate snapshots are decoder inputs. `read`, `answer`,
`need` and `bracket` are pure definitions; their correctness
theorems concern observations from a genuine ant orbit.

## Why it works

The clock fixes the possible query times of each hue. For every
hue queried at most once, take its earlier count through the
query snapshot and its later count thereafter. In a gap of
exactly five transitions only the first hue C repeats, with the
same mass throughout the four interior snapshots. Its mass is:

* (A(C)+B(C))/2 when they differ;
* 1 when both are zero;
* A(C)−1 if both are equal and positive and the bit is true,
  A(C)+1 if they are equal and positive and the bit is false.

`decoding`, `correct` check the four counts and their sum.
`measured` covers the inclusive bracket, i.e. snapshots [a,z+1).
`safe`, `short`, `usable` verify exactly when this decoder needs
the bit. It has no effect for a gap ≤4, at the endpoints, for
unequal repeated-hue counts or for a zero tie. For a positive
tie over five transitions the two possible **decoder outputs**
differ by two at every interior snapshot and by eight for the
six-snapshot integral (`loss`, `gap_area`). This sensitivity
alone does not say both choices are physically realizable for
every input.

## A genuine ambiguity without the bit

`indistinguishable`, `difference`, `ambiguity`: compare the blank
board to one initially black only at the origin, both starting
north there. At times 5 and 10 their four-count vectors agree,
and even both endpoint positions and headings agree. But at
time 5 the earlier head bit is false in the first run and true
in the second. At time 6 their Hamming distances are 4 and 2.
Thus no rule using only those common inputs, even augmented
by both endpoint poses, is universally correct for gap five.
This does not cover supplying the original board, full endpoint
difference lists or other extra data.

These are Hamming counts, not reconstruction of the intervening
coloring. No conclusion on longer gaps is asserted.
