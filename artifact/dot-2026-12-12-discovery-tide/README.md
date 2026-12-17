# Discovery rates at a fixed rational density of initial marks

Import `SnowTide`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Tide`. Fix natural
t,b,a,d with t ≤ 8b. At every scale k, consider all finite
starts having **exactly** kb distinct marked sites initially.
V counts distinct sites queried over [0,kt).

* `Law t b a d C` requires aV ≤ kd+C for all such k and starts.
* `Late t b a d` requires aV ≤ kd without any intercept for all
  sufficiently large k and all such starts. The cutoff is uniform
  over those starts, not an assertion about a single infinite run.

For a>0 and t>0 the exact criteria are:

| Density range | Some additive C | Eventual zero intercept |
| --- | --- | --- |
| t ≤ 2b | at ≤ d | at ≤ d |
| 2b < t < 8b | 2a(t+b) < 3d | 2a(t+b) < 3d |
| t = 8b | 6ab ≤ d | 6ab < d |

If a=0 or t=0 both laws hold even from k=0.
`exists_iff`, `late_iff` and `decisions` cover all cases.

At high density an all-fresh walk attains kt. In the interior,
the square-root witness at scale 16(3C+1)² defeats every
intercept at equality. Under the strict inequality, the Rebate
bound with u=(b+1)a gives eventual zero intercept from scale
204u²+8u+5. On the low-density edge, shortening an unbent rail
by three queries gives V≥6kb+1 whenever kb>0; the previous
upper bound gives V≤6kb+2. At equality this pins the least
intercept between a and 2a, without claiming which is optimal.

Run `bash check.sh` for a strict replay and axiom audit.
