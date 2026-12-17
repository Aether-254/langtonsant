# Interpolating adjacent rail endpoints

Import `SnowJetty`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Jetty`. Let V be the
maximum number of distinct sites queried in [0,N) over all seeds
with exactly B distinct initially black sites (`Surf.Wins`).

Choose a natural k with B≥1+3k+floor(max(0,k−1)²/2).
Write N₀=8B+3−11k and V₀=6B+4−7k. For N=N₀+δ:

* k=0: take 0≤δ≤5.
* k>0: take 0≤δ≤10.

Then the Glaze upper bound is

    U = floor((7N+10B+23)/11) = V₀ + floor(7δ/11).

`pinned` proves **V=U** when δ is in {0,1,3,4,5,6,9,10}
within the indicated range. At δ=2,7,8, `interval` proves only
U−1 ≤ V ≤ U. This does not assert which candidate is attained.

The three endpoints (N₀,V₀), (N₀+5,V₀+3) and for k>0
(N₀+11,V₀+7) are achieved using exact-B states. They need not
be the same state. Monotonicity and the loss of at most one
distinct site per dropped query give the lower bounds.

For a direct test from N and B with N≤8B+8, choose
k=floor((8B+13−N)/11) and δ=N+11k−(8B+3).
The same budget condition on B is still required. `sharp` and
`narrow` state the result directly using these choices.

Run `bash check.sh` for a strict replay and axiom audit.
