# Rational attainment of the maximal uniform active rate

For every natural cap k, `LangtonsAnt.Bilateral.Active.Optimum.exists_best`
produces natural z,P with P>0. For **every** B,D, `Best.iff_rate`
says the uniform upper rate B/D holds exactly when z·D≤B·P.
The uniform rate means: for each natural H, all sufficiently
long intervals of **all** orbits, including infinite starting
boards, have H·D·m≤(H·B+1)·n. Here m counts any duplicate-free
sample of timestamps in the interval of length n with at most k
sites black now and queried now or later. Take D>0 for a ratio.

* If there is no immediate test model the rate is zero,
  represented by 0/1. This need not mean eventual absence.
* Otherwise `attained` gives z>0 and an actual finite immediate
  translator realizing z hits in one period P. The pose is
  north at the origin and every one of at most k initially black
  sites is active. The period need not be primitive; the
  fraction need not be reduced. `Best.equal` gives equality of
  the ratio for any two witnesses.
* The optimal rate never decreases with k. At a **strict**
  increase from cap k to k+1, `increased` also yields a single
  constant C bounding the weighted count on every interval
  by Q·m≤q·n+C at the new optimum q/Q. No such additive
  assertion is made merely from a tie.

## Why a supremum over unbounded periods is attained

Start with cap zero. At a tie, a positive witness at the lower
cap is still an admissible model and sample at the new cap;
use it only if its rate is also an upper bound there. At strict
increase, the variational theorem supplies a violating period
sample z/P above the old rate B/D. Take H=P+1. Since the integer
gap is at least one, (H·B+1)/(H·D) is still at most z/P.

Apply the lower-cap window bound at this slack. The finite-label
argument supplies some N; outside phases already translating
with a period ≤N there is a uniform additive bound at the
relaxed old rate. Now consider the provisional witness z/P
together with the pairs (u,U) that can be realized with
1≤U≤N and 0≤u≤U. There are finitely many integer pairs, with
no bound required on how many coordinate configurations occur.
The selected maximum q/Q dominates z/P and all those pairs.

Tilt the outside estimate to q/Q. Merge it with the actual
whole-period prices for periods ≤N, charging the single final
remainder by at most Q·N. This proves a uniform additive bound
at q/Q **and** preserves a witness for it. No unbounded period
is being charged a common remainder. The argument uses
existential finite cutoffs and realizability of pairs; it is not
an algorithm for computing any of these optima.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveAverage` and its dependencies. Both modules are rebuilt
and all 22 theorem axiom reports compared exactly.
