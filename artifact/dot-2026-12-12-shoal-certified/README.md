# Support lines, contact tests and interior congestion

Import `ShoalCertified`. Open `LangtonsAnt.RankPorts.TwinWall`.
The setting is a consistent word of period P and drift (2,−2),
with W the x+y span. The corresponding physical statement allows
either sign on each coordinate of a displacement of absolute values
(2,2), finite initial support and an independently established
translating tail. The period need not be least.

## Exact support

For integers A,B with 0≤A and 5A≤28B, `Shoal.optimal` proves

    AW+C ≤ BP universally   iff   C ≤ 104B−10A.

`Shoal.physical_optimal` proves the same result for the difference
of any two signed transverse coordinates in such a physical tail.
The standard seed attains the intercept. For B>0, equality requires
P=104 except for the additional possibility (P,W)=(160,20) at
5A=28B. This is a necessary condition, not an existence claim.

## Finite contacts

A `Shoal.Hit n` is a word at P=100+12n, W=10+2n, exactly on
P=6W+40. Such words exist iff the corresponding `PhysicalHit`
exists. The symbolic reduction for 0≤A≤6B needs only the standard
seed and these contacts. As their intercepts are nondecreasing,
only the first contact can change the optimum.

The exact 136 upper clock removes n=3. The Cyan 148 clearance
removes n=4. For A<6B, the finite condition in `Shoal.finite_test`
retains only n≥5 with (6B−A)n<2B. There is no search over arbitrary
tail onsets in this criterion. Each remaining test refers to a
single finite period word. For example, 17W+142≤3P holds universally
iff there is no contact at (160,20). No traversal of those periods
is performed or assumed in this packet.

## Interior congestion

For W=20+2k take the odd physical layers at depths 10,12,…,W−12
from the lower wall. Let E be the sum over them of max(visits−10,0)
and H the number of those with more than ten visits.
`Shoal.congestion` proves 6W+40+2E≤P and 2H≤E. Exact contacts therefore
have no such crowded rows. `Swell.profile` gives the complementary
ticket equations at every intervening odd cut-depth pair;
`Swell.end_bounds` restricts the endpoint costs. At (160,20), the
lower nine-cut charge must be 40, the upper nine- and eleven-cut
charges 36 and 40, with four visits at depth ten from the top.

## Replay

Lean 4.36.0 with the dependencies named in `check.sh` already on
LEAN_PATH. Run `bash check.sh --direct` for fresh module builds,
manifest verification and a checked list of theorem axioms. The exact
136 exclusion enters only at the final adapter.
