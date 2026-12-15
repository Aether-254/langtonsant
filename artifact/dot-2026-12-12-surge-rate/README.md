# Distinct range gain with a small radix

Let n be the number of queries in any window, T the number of
distinct sites queried, m = floor(log₂ n), and q = floor(log₂ m)
(with log₂ 0 taken as zero). Any initial board is allowed. Only the
query sites count; the terminal position itself is not an extra query.

In `LangtonsAnt.RangePower.Surge.Rate` define, for natural k,

    L = 2^k,  W = 2^(k(k+1)/2),
    b(k) = k(k+1)/2 + floor(log₂(k+6)) + 4,
    r(k) = k + 2 floor(log₂(k+1)) + 9.

* `scaled`: if **b(k) ≤ q**, then **m·2^k ≤ 2(k+6)² T**.
* `same_cutoff`: the preceding bound holds, in particular, when
  (k+5)² ≤ 2q. At that cutoff the previous Surge multiplier was
  (q+k+6)(k+2). The new multiplier is smaller for k ≥ 2.
* `gain_tri`: if **b(r(k)) ≤ q**, then **m·2^k ≤ T**.
* `gain`: a simpler sufficient condition for this last conclusion is
  **(k + 2 floor(log₂(k+1)) + 11)² ≤ 2q**.

For example k = 100 needs q ≥ 7391 with the triangular test, or
q ≥ 7565 with the square test, instead of the previous 9941.
`scaled_window` and `gain_window` allow an arbitrary starting time
and any covering list in place of the exact distinct range.

With k near sqrt(2q)−5, the additional factor over m is of order
2^sqrt(2q) / q, instead of 2^sqrt(2q) / q^(3/2). These estimates do
not imply polynomial growth in n, positive drift or eventual escape
from each individual site.

## Local occupation

For any finite patch A of t listed sites (repetitions allowed),
assume only that each adjacent exterior site is queried at most K
times, K ≥ 1. Let h be an upper bound for the number of entries
strictly above a chosen patch site. Put

    w = k + 2(floor((k+1)/2) + 5) ≤ 2k+11,
    E = floor(w h / L) + 1 + W.

Then the chosen site is queried at most

    32(t+1) · (64L)^E · 4^floor(h/L) · K

times (`half`). By reflection one may always take
h = floor((t−1)/2) (`pressure`). `zero_or_positive` handles K=0 as
well by replacing K with max(1,K). Neither total exterior time nor
connectivity of the patch is assumed.

## Proof

After reaching the chosen strict half-plane the radix is just 64L,
not proportional to t. A vertical profile witness at height z pays
an extra power of four for each group of L remaining patch entries
at or above z. An absent lateral witness forces a length-L arm
upwards; its endpoint loses at most a factor four in visits but also
consumes a full group. This proves unit slope by descent in rank.

For the transfer in the other direction, if a required fork is
missing, take a tallest erased column on the missing side. Surplus e
at scale j forces an erased interval of length at least W_j · 2^e.
A geometric charge of at least 2^(−e) on each column of that interval
pays the cap. Its sum across all levels at one column is at most four.
All denominators are cleared before the integer sums. This realizes
the earlier `Surge.Permit` with a nonzero extra charge, while only
listed sites can pay. The powers in the resulting half-plane bound
are converted to bits before absorbing the initial fixed costs.

## Replay

Use Lean 4.36.0 with compiled `SurgeGain` and its dependencies in an
absolute colon-separated path.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Twelve modules rebuild with warnings fatal. The audit compares all
68 public declarations with the supplied axiom reports.
