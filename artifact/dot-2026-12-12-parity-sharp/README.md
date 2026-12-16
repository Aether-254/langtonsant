# Sharpness of the unrestricted overlap threshold

Import `PulseSharp`, namespace `LangtonsAnt.Oblique.Clock.Pulse.Swing`.
For two states that each translate from T with some positive
period ≤K, `sharp` proves that agreement on the first n reads
forces agreement on all reads **iff** n ≥ `Pulse.needed T K`:

* K≤1: zero (there is no such state).
* K=2 or 3: T+1.
* K≥4: T+4⌊K/2⌋−5.

These are unrestricted initial boards. In fact `split_last`
exhibits two boards of **infinite support** agreeing at every
earlier index and differing at exactly the first omitted bit,
index `Pulse.needed T K−1`, whenever K≥2. This does not show
sharpness under a finite-support requirement. The property
tested is equality of infinite read tapes among positive
instances, not a test that a board translates.

## Construction

Encode A and B by complementary bit pairs. A pair queries two
different sites in one horizontal row, then finishes facing
north on the next row. Each prescribed pair sees exactly one
initial mark among the two queries in its own fresh row. The induction `rows`
preserves all unqueried future rows, and `infinite` shows that
no finite set covers the remaining marks.

For K≥4 put q=⌊K/2⌋−1 and compare repetitions of A^(q−1)BA
and A^(q−1)B. They agree in exactly the first 2q−1 letters.
For K=2,3 two different constant letters suffice. To move the
periodic comparison to time T, prepend T common filler pairs
and start the observed run T steps into that experiment. Its
periodic part thus starts at T, even when T is odd.

Run `bash check.sh` for the manifest, Lean 4.36.0 replay and
axiom audit.
