# The distinct-site excess when density varies with the horizon

Import `SnowBreakwater`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Breakwater`. Let V be the
maximum number of distinct queries over [0,N) among finite starts
with exactly B distinct initial marks. On the full range
**2B ≤ N ≤ 8B**, set

    S = 3V−2N−2B,
    H = min(N−2B, floor((8B−N)/11), floor(sqrt N)).

`boundaries` shows S is nonnegative. `measured` proves

    H ≤ 3S+5,           S ≤ 11H+29.

This covers moving densities as well as fixed ones. In particular,
wherever H grows without bound the maximum excess is of order H.
No sharp constants are claimed. `Surf.Wins` describes both a
realizing start and domination over all such starts; `joint`
includes the existence of the maximum. The maximizing seed need
not be the same at different scales.

## Direct alternatives

`alternatives` gives a stronger lower statement: at least one of

* V=N,
* 8B−N ≤ 11S+2,
* 6N < 27S²+86S+195

holds. The matching upper statements are S≤N−2B,
11S≤8B−N+69, and 2·max(0,S−8)²≤215N+730.

The rail followed by a reflected reverse arm controls the
near-all-fresh region. Its integer rail length is rounded up,
at a cost of dropping at most five queries on an unchanged
exact-B board. For the shortest cases a bare spiral suffices.
The rail with elbows followed by a staircase controls the other
side. The proofs combine their separate bounds using
3N=4(N−2B)+(8B−N). All sizes and cutoffs here are exact integer
inequalities; no density or large-N hypothesis is implicit.

Run `bash check.sh` for a strict replay and axiom audit.
