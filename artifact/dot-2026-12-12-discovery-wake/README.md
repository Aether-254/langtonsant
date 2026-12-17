# Sharp first-discovery costs on arbitrary windows

Import `SnowWakeWindow`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Wake`.

For a window [T,T+n), define **G** = V(T+n)−V(T), where V
counts distinct queries from time zero. Define **D** as the
number of first-ever queries in that window whose site was
initially black (`marks`). Neither is computed by restarting
the ant at T. In particular D does not count repeated black
reads and it does not include black marks discovered before T.
`balance` gives G = D + the number of fresh white queries.

## Universal, sharp

On **any** starting board, even infinite:

* `all`: **5G ≤ 3n+6D+11**.
* `positive`: **5G ≤ 3n+6D+9** whenever T ≥ 1.

For each domain these are the least nonnegative constants,
even when restricting to finite boards (`sharp`,
`finite_sharp`). On the blank board facing north, [0,8)
gives G=7, D=0, and [1,8) gives G=6, D=0 (`witness`).

## Reusing actual history

`follow_chain` reuses Hail's verified transitions, starting on
any compatible ordinary row. Ordinary rows remain ordinary;
retaining the final unspent reserve avoids charging an
exception outside the window. `one` and `two` use rows 7,8,12,31
of the existing certificate, keyed by the actual predecessors.

For T ≥ 2, `quiet` gives 5G ≤ 3n+6D+7 if no old black read
lacking a positive-time predecessor occurs within the window.
This excludes at most one special time, not all revisits.
`settled` removes D as well under the stronger condition
that every black read in the window has a positive-time
predecessor. `eventual` deduces an eventual bound on finite
boards, without claiming that +7 is optimal there.

Run `bash check.sh` for strict replay and axiom audit.
