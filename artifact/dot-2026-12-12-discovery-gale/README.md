# Exact start times for the even line

Import `SnowGale`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Gale`.
Write V(t) for the number of distinct query sites in [0,t)
from the **same initial state**. A start T is good when

    5·(V(T+n)−V(T)) ≤ 3n+11 for every n ≥ 0.

The difference counts first-ever discoveries, not the number
of distinct sites in an isolated run restarted at T.

## Contact criterion

For any state covered by a finite list of B black sites,
suppose 5V(N) = 3N+6B+11. Then for every T ≤ N, `from_contact`
proves T is good iff 5V(T) ≥ 3T+6B. Necessity uses n=N−T.
Sufficiency uses Hail at T+n, including times beyond N.

## Closed form for the even line

Use the origin facing north and exactly B initial marks at
(−2j−2,0) for 0 ≤ j < B. This is the even line of Cape,
with N=8B+13. The exact good starts (`starts`) are:

* B=0: all T.
* B=1: T=3,4 and every T ≥ 6 except 10.
* B≥2: every T ≥ 8B−2 except 8B+2.

The proof uses `early` and `travel` for exact prefix values.
For T > 8B+8 a separate argument (`safe`, `late_start`) uses
the known positive-time visit to the initial head and the
known first visits to each initial mark. Thus the whole
infinite tail is covered.

The least M such that **all** T ≥ M are good is zero for
B=0 and 8B+3 otherwise (`cutoff`). This does not say every
earlier start fails. For B>0, `fails_by_one` gives the exact
failure at T=8B+2 and n=11. Hence no M works across all finite
seeds (`no_uniform`); the counterexample seed varies with M.

Run `bash check.sh` for strict replay and axiom audit.
