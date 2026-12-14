# A diverging surplus for nontranslating record signals

Import `RecordDictionary`; namespace `LangtonsAnt.FinitePassage.Span`.
Run `bash check.sh "$LEAN_PATH"` in Lean 4.36.0 with the absolute
search path containing `RecordSignal` and its dependencies.

Fix the initial rectangle covering the ink. Read one bit per tick:
whether the arrival enlarges any side of the running enclosure. Fix
**any** suffix starting at T and let p(n) count the distinct n-bit
words at starts t≥T, including overlapping words. Lower bounds use
explicit lists of distinct witnesses (`HasFactors`); upper bounds
use any list covering all starts (`Covers`).

## Dichotomy

* If the trajectory eventually translates, p(n) is bounded. In fact
  if the bit signal repeats with period q>0 from U, then
  p(n) ≤ max(U−T,0)+q for every n.
* Otherwise p(n)≥n+1 at every length, and p(n)−n tends to infinity:
  for each K and all sufficiently large n, p(n)≥n+K. The threshold
  may depend on T and K.

Thus each of the following is equivalent to eventual physical
translation: (i) p(n)≤n at some length, (ii) p(n) bounded, or
(iii) p(n)≤n+K at arbitrarily large lengths for one fixed K. These
are properties of an entire infinite suffix, **not** low counts on
a finite observed prefix. There is no assertion of universal capture.

## Proof idea

No translation implies arbitrarily long record-free intervals in
every suffix. Escape implies records continue indefinitely, so one
can take arbitrarily long *complete* gaps 10^k1. An occurrence of
0^n1 gives n distinct n-factors beginning with zero. Choose K distinct
complete gap lengths: for large n the first one of each gap starts
an additional factor, distinguished by the offset of its next one.
Separately, `zero_special` shows 0^n admits both right extensions for
every n, and `double_special` gives arbitrarily large lengths with
two distinct right-special factors.
