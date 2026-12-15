# Hamming spectra of historical record signals

Import `RibbonSpectrum`. Run `./check.sh "$SEARCH_PATH"` with absolute
paths containing `RibbonGain` and its transitive imports to rebuild
all eleven modules in Lean 4.36.0 and compare the axiom reports.
Namespace: `LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum`.
No Plans or Routes premise.

Fix a trajectory and historical rectangle. A(t,n) counts enlarging
departures at ticks t,...,t+n−1. E(t,p,n) is the Hamming distance
from the four-mark beat (residues 0,14,47,57 modulo 104) starting
at comparison phase p. The start and phase are separate parameters.

## Three equivalents of nontranslation

Under `InkRectangle s a b c d` (all initially black sites enclosed),
absence of any translating tail is equivalent to each of:

* `Equal` (`equal_iff`): E(t,p,n)/n tends to 1/26 as n tends to
  infinity, uniformly in t,p.
* `Mean` (`mean_iff`): the average of E(t,p,n)/n over p=0,...,103
  tends to 1/26, uniformly in t. In fact `average` proves exactly
  ∑ₚ E(t,p,n) = 4n + 96 A(t,n) for every interval, without any
  enclosure hypothesis.
* `Loose` (`loose_iff`): for every K>0 and arbitrarily large n,
  one interval and some three consecutive phases p,p+1,p+2 on it
  have all three error rates at most (1+1/K)/26. Neither t nor p
  need be fixed across the windows. The three targets have disjoint
  ones at each offset. On a translating tail of period P>0, once
  the records cycle from U, `triple` shows that every n greater than
  26(U+P)+309P forces at least one of the three rates to be strictly
  above (1+1/P)/26, at every start.

Nontranslation uses uniform event sparsity for an enclosed board.
A translating tail gives a positive-period signal cycle. For such a
cycle from U, `density` proves n ≤ P A(t,n) + U + P: in particular the
positive asymptotic density lower bound 1/P is uniform in the start.

## Which periods force a gap at every phase?

Suppose the record signal has any period P>0 from U. For t≥U,
write A=A(t,P). On the synchronized block of length 104P:

* gcd(P,104)≤4: E(t,p,104P) = 4P + 96A (`exact4`).
* 13 does not divide P: E(t,p,104P) ≥ 4P + 88A (`lower13`).
* 52 does not divide P: E(t,p,104P) ≥ 4P + 52A (`lower52`).

These hold at each p, not just on average. The per-event
coefficients relative to record density are 12/13, 11/13 and 1/2.
For example `all52` gives n + 13 A(t,n) ≤ 26 E(t,p,n) + 14(U+104P)
at arbitrary starts and lengths. `all4` and `all13` include the
corresponding finite endpoint costs. With `density`, `separated`
and `translation_above` show a fixed positive gap above 1/26 on **all**
sufficiently long windows, at **every** phase, if any physical or
record period is not divisible by 52. No converse is asserted.

The arithmetic uses a 104-copy orbit for each actual record in
one P-block. `occ_gcd` reduces the coincidence count to the gcd by
a double sum. The target residues are distinct modulo both 8 and 13.
Closed evaluations are small: a divisor check, seven small-gcd
representatives and the two single-bit phase sums.
