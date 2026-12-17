# The two-block price at every positive optimum

In `LangtonsAnt.Bilateral.Active.Billing`, let q/Q be the optimal
uniform active-count rate at cap k, with q>0 and Q>0 as witnessed
by ActiveOptimum. Work on any source, any start b, and any two
duplicate-free samples of hits in [b,b+B) and [b+B,b+2B).
Let x and y denote their lengths.

`certificate` chooses B>0, C and M≥2B, uniformly before any
source or interval. Each B-block satisfies Q·x≤q·B+C. Moreover,

    Q·y > q·B  ⇒  Q·(x+y)+C < q·(2B).

Thus a positive overrun is at most C and requires the preceding
block by itself to be below its price by **more** than C. Adjacent
overruns cannot occur. The rules hold with these same constants
for both notions of hit:

* true: at most k currently black sites queried now or later;
* visible: at most k currently black sites queried within the
  next D positions, for any fixed D≥M, including lag zero.

## Why the exact price has a local two-block bound

At an intermediate optimum take the affine intercept C from
ActiveGrowth. The strict-jump argument of ActiveTrigger supplies
N,L,d: a near-optimal window with q·n≤Q·x+A and n>L+d·A has a
sampled hit by lag L+d·A with positive translating period ≤N
from that hit on. Choose B **strictly larger than L+d·C** and
divisible by all positive periods ≤N.

If the claimed two-block deficit failed, the hit with A=C would
lie strictly before the second block. Hence the source already
translates at b+B. The second block spans a whole number of its
periods, so its exact price follows from ActiveStability, even
when its first timestamp is not itself low. At saturation q=Q
the length bound suffices.

Finally ActiveDeadline transfers both visible samples, with their
relative positions unchanged, to one true active profile on the
same two-block interval. The cutoffs are existential. This is an
existence theorem for local price inequalities, not an algorithm
for finding the constants.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveDeadline`, `ActivePlateau` and their dependencies. Both
modules are rebuilt and all 14 theorem axiom reports compared exactly.
