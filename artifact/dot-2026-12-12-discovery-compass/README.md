# A critical quadratic bound on the all-fresh turn excess

Import `SnowCompassFinal`. Namespace:
`LangtonsAnt.Oblique.Clock.Snow.Winding.Compass`.

On any board, suppose every query in [0,N) is new. Put W equal to
the number of white queries there, and D=|2W−N|. Then `colors`
gives **D² ≤ 4N+24**. On finite data with B initially black cells
put E=max(N−2B,0). Then

* `finite`: E² ≤ 8B+4E+24;
* `finite_square`: max(E−2,0)² ≤ 8B+28;
* `finite_linear`: 4E ≤ 2B+27 and 8E ≤ 2B+83.

The position after the final update is unrestricted. The bounds
include N=0 and N=1. The coefficient 4 matches the leading term of
the separate discovery-fringe construction: B=2k(k−1), N=4k²−1,
D=E=4k−1. No optimality is claimed for the additive terms.

## Four cuts and one extremum

`Arc.balance` combines the clipped-height bound in four orientations.
After restricting rises to the active quadrant, at most one charge
occurs per two consecutive edges. In fact a positive quarter-turn
crossing prevents a charge on both the crossing step and the next
step. `skipped` and `Arc.sharp` use this signed contribution, which
is needed to keep the exact coefficient 4 without any linear D term.

Rotate the chord between the first and last queries into the closed
northeast quadrant. Split at a maximum-y vertex. The half-turned
prefix ends at minimum height, and the suffix begins at maximum
height. In each piece one moving chord is confined to the closed
lower half-plane, so its signed quarter-turn sum is just a difference
of sector labels. The other chord pays the four-cut budget.

If the final vertex is a maximum, the prefix alone suffices.
Otherwise the split is strictly above both endpoints. The retained
endpoint potential is antitone in this region, so the two signed
boundary terms cancel in the favorable direction. The shared query
is counted once. Reflection handles the opposite sign. For every
natural R, `unsigned` yields

    (4R+1)D ≤ N+3 + 8R + 16R².

Taking R=floor((D+2)/8) gives |8R−(D−2)|≤4; the rounding loss
in the square is at most sixteen. The linear D terms cancel.

Run `bash check.sh` for strict replay and axiom comparison.
