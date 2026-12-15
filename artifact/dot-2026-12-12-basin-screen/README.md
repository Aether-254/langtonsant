# Discovery pressure from cyclic shadows of dark first visits

Import `BasinScreenReport`, namespace `LangtonsAnt.Basin.Screen`.
These results are independent of the outstanding paired bank.
They require a translating tail of **positive** period P, but allow
any initial board, including infinite support. Write M for the maximum
absolute component of its drift, K for the exact steady gain per P
steps of the distinct-visit count, and C for the corresponding gain
of the number of distinct visited sites black in the original board.

## The projected mask

Turn the displacement so its largest absolute component is positive
east, picking x on ties. Rotate the positions at the same time.
For each rank-zero full-drift phase whose first read is black, take
the rotated x-coordinate modulo M. Let D be the set of these
residues, with duplicates removed. `mask_iff` identifies the exact
coordinates used, including the onset time T. The zero-drift case
uses the empty set.

Put q=|D| and f=# {x∈D : x−1 mod M ∉ D}. Thus f counts starts of
marked runs, including the wrap-around, except that f=0 when all
residues are marked. Let A_w count the distinct cyclic starting
residues whose forward interval of width w meets D. Then

    A₁ = q,    A_w ≤ min(M, q+(w−1)f),    f ≤ q ≤ min(M,C).

Indeed a start not itself marked must be one of at most w−1 positions
immediately before a marked run (`detach`, `cluster`). Repeated black
labels at different heights over the same residue are charged only
once. Intersecting shadows from several residues also pay only once.

## Consequences

`exact_cost` and `clustered` prove

    6M ≤ K + A₁ + 2A₃ + A₉
       ≤ K + q + 2 min(M,q+2f) + min(M,q+8f).

Only the **surcharge** in the first line is exact; the inequality
does not claim any realizing trajectory. The second surcharge is
no larger than the earlier
[min(1,M)+2 min(3,M)+min(9,M)]·C (`stronger`).

`layers` gives 2M≤K, 3M≤K+q, 5M≤K+3q+4f, 6M≤K+4q+12f.
In particular `discovery` gives a tiered bound in K,C even when
only the scalar gains, not their positions, are available. On
finite-support backgrounds C=0 recovers the six-height rate.

Use `bash check.sh --direct` with the Wing, Basin-rate, Tier and
Spray prerequisites prebuilt, or `bash check.sh` in a checkout
exposing their modules to Lake.
