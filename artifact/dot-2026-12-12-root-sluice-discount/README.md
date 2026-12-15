# A strict additive discount at every cache width W ≥ 2

Import `SluiceDiscount` and open `LangtonsAnt.BlackCountBound.Sluice`.
Lean 4.36.0; pass absolute compiled paths for `SluiceLexicon`,
`OrchidGrowth` and their transitive imports to `bash check.sh "$LEAN_PATH"`.
This builds in a fresh directory and compares the public axiom audit.
Verify the manifest with `sha256sum -c SHA256SUMS.txt`.

## The size of the discount

For W > 0 let L(W) = `Lexicon.count W` count legal read words, and
D(W) = `denominator W` = 1 + (3L(W) − L(W+1))/2 be the quiet-key
event denominator. Write H(W) for the number of omitted keys:

    H(W) = (L(W+1) − L(W))/2 = L(W)+1 − D(W).

This is **not** the net saving: one slot is spent on an event or the
terminal snapshot. The actual additive saving in the denominator is
L(W) − D(W) = H(W) − 1. No multiplicative discount is asserted.

* W = 1: H(1) = 1, D(1) = L(1) = 2. The net saving is zero. The
  all-width closed form `rounded` returns 2 in this case. The
  positive-width event bound therefore uses floor(n/2), not n.
* W ≥ 2: `Bridge.power`, `Bridge.growing`, `omitted`, `savings`
  and `exact_discount` certify

      H(W) ≥ 2^ceil(W/2),
      80 · 1000^W · H(W) ≥ 61 · 1501^W,
      D(W) < L(W).

  More precisely, for k > 0, H(2k) ≥ B(k) and H(2k+1) ≥ 2B(k),
  where B(k) is the two-state ORCHID bridge count `count true k`
  in `LangtonsAnt.Pigment.Orchid`.

## Directly computable bound

For W ≥ 2 set

    S = max(2^ceil(W/2), ceil(61 · 1501^W / (80 · 1000^W))),
    C = min(2^W, floor(14 · 17^W / 10^W)),
    R = C + 1 − S.

Then S ≤ H(W), D(W) ≤ R < C, and L(W) − D(W) ≥ S − 1.
The auxiliary functions `saved` and `simple` implement S and R
only for this W ≥ 2 estimate. Use `rounded` for all W > 0:
it returns R for W ≥ 2 and handles W = 1 separately as above.
Neither C nor R is presented as an exact language cardinality.

For any initial board and a ≥ W > 0, `rounded_bound` gives

    floor(n / rounded(W)) ≤ M+E

for **black** cache misses and evictions on n transitions [a,a+n).
This needs no read tree evaluation. As usual a strict denominator
improvement need not change a given finite integer quotient.

## Argument

An open W-key has a fresh next position. The Sluice deletion
counts one distinct omitted key for every open black-initial W-key.
Prepend one protected western site to each balanced ORCHID bridge
for W=2k. For W=2k+1 use either a two-site western entrance from
above or one from below, with the matching ORCHID free region.
Each resulting script has W+1 distinct query sites. Its W-key is
black-initial and open. Removing the last letter loses no information:
its total black-read count is fixed at even W; at odd W the second
letter identifies the entrance and thus the total. These injections
supply the lower bounds without enumerating W-read dictionaries.
