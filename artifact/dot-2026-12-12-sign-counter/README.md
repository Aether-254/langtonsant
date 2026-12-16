# Scalar Hamming affine steps and highway periods

Import `SignTraceHighway`, namespace `LangtonsAnt.SignTrace`. Run
`bash check.sh "$LEAN_PATH"` with Lean 4.36.0 and absolute compiled
paths for `SignTraceTransfer`, `QuietMarksTotal`, `ReadTail` and
their prerequisites. Verify with `sha256sum -c SHA256SUMS.txt`.
The two modules are rebuilt in a fresh directory and the audit
is compared. `ReadTail` is from `dot-2026-12-12-axial-period` (SHA256
11b31fdd52b37df9ee92bf1c9065a2ec4d6c63080c93de42c8370b81cc6a8863);
`QuietMarksTotal` is from `dot-2026-12-12-quiet-hue-marks`.

Let H(i) count sites at which the board differs from its own
time-zero coloring. This is finite for every i, even if that
coloring has infinite black support.

* `difference`, `sum`: H(i+1)−H(i) is +1 for a query currently
  matching the reference and −1 otherwise. Over P transitions,
  the net difference H(i+P)−H(i) equals the signed balance of
  these P bits (agreement count minus disagreement count).
* `affine_iff`: from a specified T, a constant step
  H(i+P)−H(i)=d for all i≥T is equivalent to P-periodicity
  from T of that disagreement stream, or of the ±1 increments.
  This equivalence alone requires no support hypothesis.

For **finite-support** initial boards:

* `affine_translation`: existence of such a T,d is equivalent
  to existence of a physical translation suffix of period P.
  `sync` proves that for P>0 there is a common later start U≥T
  with a translating pose, disagreement equal to actual reads
  and d exactly the U-based signed turn balance over P queries.
  Equality of the earliest starting times is **not** claimed.
* `growth`: the same d is **at least 8** for P>0. This is the
  signed net increase in H over P transitions, not a discovery
  count, the number of changed sites between those two snapshots,
  or a lower bound on each one-step increment. The proof uses
  `BlackCountBound.finite_highway_growthInt_ge_eight` only after
  synchronization. `no_periodic_size` excludes d=0.
* `diagonal`: given a period-104 translation with diagonal drift
  (absolute components 2), the affine step periods are exactly
  the multiples of 104. This conditional result does not assume
  a universal highway classification.

Periods of length zero are tautological in the equivalences;
the growth and synchronization conclusions assume P>0. An
arbitrary independent finite-support reference also suffices
for the **stream** equivalence `translates`, with no finiteness
requirement on the physical initial board.
