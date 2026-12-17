# Two-sided square-root law at every sufficiently large scale

Import `SnowSurf` in namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Surf`. For fixed natural
b,t satisfying 2b<t<8b and every m≥121(t−2b), put B=mb and N=mt.
Maximize V, the number of distinct sites queried during [0,N),
over all finite seeds with exactly B distinct initial marks.
Writing S=max(0,3V−2N−2B), `square_root` proves

    m(t−2b) ≤ 5 S²,       S² ≤ 128 mt.

Thus throughout the open density interval the positive excess has
square-root order on **every** sufficiently large integer scale,
not just a subsequence. The constants are not asserted optimal.
`Wins` specifies both attainment and domination; `best` proves
that the maximum exists for every B,N.

For the lower bound choose the largest k with
3k²+k+12 ≤ m(t−2b). The cutoff ensures k exists and 11k≤m.
The two budget conditions in Harbor.lift then hold with no
divisibility requirement. It gives an exact-B witness with S≥k,
so m(t−2b)<3S²+7S+16 by maximality. For the upper bound the
signed first-color estimate gives 2(max(0,S−8))²≤215N+730.

The seeds may depend on m. Neither endpoint density nor any
fixed-board asymptotic is included in this square-root law.

Run `bash check.sh` for a strict replay and axiom audit.
