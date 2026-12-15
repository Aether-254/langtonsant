# A constant charge per profile drop

Every bound here holds on arbitrary boards, at any starting time.
The window contains n queries; the terminal position is not an
additional query. Let T count distinct sites among those queries,
m = floor(log₂ n), q = floor(log₂ m), with log₂ 0 = 0.

## Distinct range

In `LangtonsAnt.RangePower.Surge.Plateau` use

    W(k) = 2^(k(k+1)/2),
    b(k) = k(k+1)/2 + floor(log₂(k+6)) + 4,
    r(k) = k + floor(log₂(k+8)) + 5.

* `scaled`: whenever **b(k) ≤ q**, we have
  **m · 2^k ≤ 10 (k+6) T**. The earlier Rate bound at this
  same cutoff has multiplier 2(k+6)² instead of 10(k+6).
* `gain_tri`: whenever **b(r(k)) ≤ q**, we have **m · 2^k ≤ T**.
* `gain`: a simpler sufficient condition for that conclusion is
  **(k + floor(log₂(k+8)) + 7)² ≤ 2q**.

At k=100 the triangular test requires q ≥ 6226 instead of
7391. For k near sqrt(2q)−5, the extra factor over m in the
range estimate is of order 2^sqrt(2q)/sqrt(q), rather than
2^sqrt(2q)/q. No polynomial lower bound in n is asserted.
`scaled_window` and `gain_window` allow any covering list and
arbitrary starting time.

## Local pressure

For a list of t patch sites suppose that each adjacent exterior
site has at most K visits, with K ≥ 1. A patch site with at most
h listed sites strictly above it then has at most

    32(t+1) · (64 · 2^k)^E · 4^floor(h/2^k) · K,
    E = floor(16 h / 2^k) + 1 + W(k)

visits (`half`). Reflection allows h = floor((t−1)/2)
(`pressure`). The earlier coefficient multiplying h was
k + 2(floor((k+1)/2) + 5) rather than 16; either estimate
can be used for small k. `zero_or_positive` also handles
K = 0 by replacing K with max(1,K). No assumption restricts
how often the trajectory can re-enter the patch.

## Proof

For each column let d be the drop in profile height across the
current row. At scale j only the first W(j) sites of an old
superlevel component can lose a capped-length award. When
d > 2 W(j), every one of the preceding W(j) columns is low
on the next row. Longitudinal transport forces their old
heights to be at least the disappearing height minus one.
Consequently only the very top level can lose a prefix award
at that column. For smaller d the old shallow loss can be
clipped at d; a missing fork is charged with slack specific
to scale j, not the full ladder height k.

The normalized reserve at scale j uses d when d ≤ 2 W(j),
and 4 W(j) otherwise. Its change pays for crossing from one
regime to the other. Summing all levels and scales costs at
most 16 W(k) per changing site, with **no factor k**.
Only the radix still contributes a linear factor k+6
when the occupation bound is converted to bits.

## Replay

Use Lean 4.36.0 with compiled `RateGain`, `RatioBudget` and
their dependencies in an absolute colon-separated path.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Eleven modules rebuild with warnings fatal. The audit compares
46 declarations with their supplied axiom reports.
