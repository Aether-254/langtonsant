# A physical Hamming decoder from a small endpoint

Import `QuietHueMarks`, namespace
`LangtonsAnt.BlackCountBound.Sluice.HueMarks`. With Lean 4.36.0
run `bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietHuePoly` and transitive dependencies, including the physical
Calyx dictionary. This rebuilds the modules in a fresh directory
and compares every public theorem axiom report. Check the files
with `sha256sum -c SHA256SUMS.txt`.

## What the decoder observes

Fix any ant state s, possibly with infinite initial black support.
The reference board is s.board at time zero. Write H(t) for the
number of sites differing from it at t. Consider n queries at
times [a,a+n), hence n+1 snapshots. One **shared** symbol answers
the entire bracket, for arbitrary a and n. The following inputs
suffice:

* n and the requested relative time i, 0≤i≤n;
* the side of one endpoint (left or right), its scalar H value,
  and a public cap k at least that value;
* the auxiliary symbol from the roster below.

No absolute time a, endpoint positions, initial or final directions,
parity clock, four hue counts, reference colors or site lists are
required. If both endpoint totals are known, use the smaller one,
breaking ties to the left, and take k equal to it. No separate side
bit is then needed. `small` proves this instance; `Limited n k K`
means a single decoder for all boards and all starts with either
endpoint distance ≤k, using the two totals and K symbols.

## Tape, mask and reconstruction

A roster entry is a pair of words.

1. The n physical reads belong to the Calyx tree. Replaying their
   north-facing Ledger model preserves the collision relation:
   two query indices refer to the same site in the model iff they
   do in the actual trajectory (`recovery`). The filtered list
   `visits` thus recovers the full equivalence class of any query.
   The Boolean tests `firstAt` and `lastAt` compute exactly whether
   it is the earliest or latest member (`first`, `last`). The
   snapshot a+n itself contributes **no** query.
2. Visit each distinct queried site once in reverse order of its
   first appearance. Its mask bit says whether it differs from the
   time-zero coloring at the selected endpoint. The order and the
   index of every query are determined by the collision relation
   (`aligned`, `entry_eq`). The number of true bits is at most k.
   We use this same order whichever endpoint was selected.

To test a queried site at snapshot i, XOR its endpoint mask bit
with its visit parities before i and before the selected endpoint.
This recovers the pre-query sign when i is the query's own index.
An already changed site reduces H by one; any other site increases
it by one. Integrate the signed changes from the known endpoint.
`shared` proves that one and the same symbol answers **both** all
total Hamming questions and all difference-membership questions
at any queried site throughout the bracket. The latter additionally
take the relative query index j<n. This is not recovery of original
colors or of absolute site coordinates.

## Alphabet price

Let L(n) be the exact Calyx language size; span(w) counts distinct
queried sites. Put V(m,k)=Σ_{j=0}^k choose(m,j), with coefficients
past the row equal to zero. `price`, `expansion`, `budget`, `binomial`
and `polynomial` give

    size(n,k) = Σ_{w in tree(n)} V(span(w),k)
              ≤ L(n) V(n,k)
              ≤ 14 · (17/10)^n V(n,k)
              ≤ 14 · (17/10)^n (n+1)^k.

`capped` gives the integer-rounded uniform alphabet in the two-total
model. `zero` removes all mask cost when either endpoint agrees
with the reference. The exact price is that of the stated roster;
it does not assert that each pair is physically realizable, that
the alphabet is minimal or that a particular search is efficient.
