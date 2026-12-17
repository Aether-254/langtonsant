# Dense initial marks: a constructive envelope and interior excess

Import `SnowHarbor`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Harbor`. Let N denote
the number of queries (times [0,N)), V the number of distinct
queried sites, and B the number of distinct initially black
sites. Define

    base(B,N) = min(N, ceil((2N+2B)/3)).

* `lower` and `envelope`: for every N ≤ 8B+8, some finite seed
  with **exactly B** initial marks attains V ≥ base(B,N).
* `upper`: for every finite start and N, writing
  Z=max(0,3(V−base(B,N))−8), one has 2Z² ≤ 215N+730.
  `upper_active` works even for arbitrary boards if B covers
  initially black queried sites; its right side is 40V+175N+730.
* `lift`: if 2B+3k²+k+12 ≤ N and N+11k ≤ 8B+8, some exact-B
  seed attains 3V ≥ 2N+2B+k.
* `interior`: for each fixed rational density 1/8 < b/t < 1/2
  and every k≥1, take B=16k²b, N=16k²t. The lower excess k
  above 2N+2B in 3V has square-root order in N. At the excluded
  endpoints N=8B and N=2B that excess is at most 6 and 0
  respectively (`edge_low`, `edge_high`).
* `deviation` gives an all-fresh family with V−base=2j+1,
  N≤5(2j+1)². None of these constructions claims a positive
  asymptotic discovery rate on any one fixed finite board.

The mixed construction in `SnowHarborMix` starts with a
ratcheted rail reaching its Ready zone, makes two forced old
queries, then follows a fresh staircase of m white/black pairs
and three last whites. The full n-query witness, using b rail
marks and m staircase marks, has B=b+m, n+11k=8b+2m+8 and
V+7k=6b+2m+7, with every initial mark queried. Rounding b gives
N≤n≤N+5. Truncation on the **same** board costs at most one
distinct site per dropped query and preserves exactly B total
marks, though some may now be unqueried. The short cases use
the earlier all-fresh family, blank or one-mark notch.

Run `bash check.sh` for a strict replay and axiom audit.
