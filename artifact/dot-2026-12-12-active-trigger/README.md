# High active-count frequency forces early translation

In `LangtonsAnt.Bilateral.Active.Trigger`, a low time at cap k
means that at most k currently black sites are queried at some
nonnegative lag (including zero). Samples are duplicate-free and
need not be sorted or contiguous. Sources may have infinite support.

* `alarm`: given a uniform rate B/D (D>0) at cap k and a strictly
  larger q/Q, choose N,C independent of source and interval. If a
  cap-(k+1) sample of size x on [b,b+n) has **Qx>qn+C**, one of the
  sampled timestamps already translates from then on, on the same
  orbit, with some positive period at most N and nonzero drift.
* `chase`: suppose the optimal cap rates z/P and q/Q satisfy the
  strict jump zQ<qP. Put D=(Q+1)P. Choose N,L before the source,
  interval and error A. If Qx+A≥qn and n>L+DA, there is such a
  sampled timestamp no later than b+L+DA. In particular
  `Chases.onset` bounds the true earliest onset and primitive period
  by b+L+DA and N, respectively.
* `primitive`: at that strict jump **all** maximizing primitive
  periods are bounded by one N. A tested positive translating
  period R, with a cap-(k+1) sample on that very period achieving
  the ratio q/Q, can be nonprimitive. It has R=H·a and drift
  w=a·v for a positive integer a, where (H,v) is the same orbit's
  fundamental period and drift. It is H, not R, that is bounded.

By ActiveGrowth's strict increase, `interior` gives both the
onset and the primitive bound at every optimum strictly between
zero and one, with one common choice of N.

The proof charges the sampled prefix before the first bounded-period
hit using the previous cap's slightly relaxed rate. It charges the
remaining interval at the exact new rate. The strict inequality
pays at least one unit per prefix step after clearing denominators.
On a maximizing period, repeat the original sample on that actual
orbit, not on a different normalized model. The short period thus
retrieved belongs to the same source and the primitive divisibility
law applies. No corresponding bound is asserted at a tied endpoint.
The constants are existential, not effective search cutoffs.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveGrowth`, `CanonicalClock` and their dependencies. Both
modules are rebuilt and all 13 theorem axiom reports compared exactly.
