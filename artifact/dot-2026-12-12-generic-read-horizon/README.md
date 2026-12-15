# A finite read-tape criterion for a translating tail

Import `ReadHorizon`, namespace `LangtonsAnt.Oblique.Clock`.
A state is `Local s R` if every **initially** black point lies in the
closed square of radius R about its initial head. No current heading,
origin, drift, black count, or promise of an eventually translating
orbit is supplied to the observer.

## One proposed period

For P > 0 compare the readings at i and i + P at each index

    0 ≤ i < P × max(4, R + floor(P / 4) + 1).

Agreement is **equivalent** to a period P translation from the start
of this state (`Echo.force`, `window_iff`, `test_iff`). This is a finite
hypothesis on a real run, not a statement conditioned on knowing its
future. It uses P extra tape entries beyond the last pair index.
For instance P=104, R=6 costs 3536 readings in all.

The proof first excludes a nontrivial rotation between two copies:
four full blocks of lag comparisons would make such a rotation
perpetual, since it cycles through the same finite footprint.
`Echo.heading` needs no support restriction. With matching headings,
the complementary arcs of a block bound how many copies can still
touch an initially marked point or a point changed in the first
block. After that, both comparison boards are white there.
The exact ray criterion in the chord-decision packet then extends
the finite agreement to every future comparison.

If the matching heading and the observed displacement v after one
block are available, `Echo.lock` only needs

    P × (1 + floor((R + floor(P / 4)) / max(|vx|, |vy|)))

comparisons for v nonzero. Separately, `near_bound` proves that on
a genuine translating run every visit to the R-square occurs strictly
before this latter time. Neither upper bound is asserted optimal.

## A bounded search for the exact first clock

Give `recover R T K xs` a genuine read prefix of at least

    expense R T K =
      T + K × (1 + max(4, R + ceil(T / 2) + floor(K / 4) + 1))

bits. The allowance ceil(T / 2) accounts for every site toggled
before the proposed onset limit T and for movement of the head.
The procedure tests positive periods in increasing order at T and
then scans backward for the last mismatch.

* `Sample.recover_iff`: the result is `some (t,P)` exactly when the
  true first physical onset t and primitive positive period P lie in
  the search box t ≤ T, P ≤ K. The drift is uniquely determined for
  the underlying state, not supplied or returned by the observer.
* `Sample.none_iff`: the result is `none` exactly when **no** positive
  translating period in the search box exists. This is not a negative
  answer for all future onsets or for unbounded periods.

`Sample` requires a genuine prefix, not an arbitrary possibly
unrealizable string. The code does not assume the general highway
conjecture. Run `bash check.sh` to check the manifest, replay the
imports and this module with Lean 4.36.0, and compare the axiom
reports and one size calculation. No proof relies on that calculation.
