# Every fixed finite ant has the exact same eventual intercept

Import `SnowSquallFixed`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Wake.Squall`.
Fix **one** starting state s of finite support. Let G(T,n)
be the number of first-ever queries in [T,T+n), with no
reset of the ant or the visit history.

* `fixed`: There is M such that **5G(T,n) ≤ 3n+C** for
  every T ≥ M and n ≥ 0 **iff C ≥ 6**.
* `bursts`, `equality`: Arbitrarily late starts have three
  consecutive first-ever white queries. Equality at n=3
  recurs arbitrarily far along this same orbit.
* `all_fresh`: For a fixed length k, windows with all k
  queries fresh exist arbitrarily late iff k ≤ 3.

This is sharpness of the additive term at slope 3/5, **not**
optimality of the slope. No assumption is made about eventual
translation, and no seed is chosen as a function of time.

## Why a burst must occur

By escape from every finite set, some signed diagonal ±x±y
is unbounded above (`diagonal`). Choose an aligned level K
above the entire prefix through both the requested time and
the late-safety threshold. Every signed diagonal unbounded
above allows arbitrarily high such levels (`cofinal_in`).

At first entry the step climbs to K, and axis parity forces
a white right turn to climb again to K+1. The next right turn
returns to level K at a **different** site. Before the first
entry all sites were strictly lower, and the intervening one
was higher, so the third site is also fresh. All three reads
are white by late safety. A third turn returns to the actual
predecessor. The four sign choices and all incoming headings
are treated in `bend` and `at_level`.

The upper bound comes from Windward. Run `bash check.sh`
for strict replay and axiom audit.
