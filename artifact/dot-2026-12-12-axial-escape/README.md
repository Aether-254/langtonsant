# Port currents and polynomial escape from axial boxes

Theorems are in `LangtonsAnt.AxialCurrent`. Run `bash check.sh` here in
the release checkout with Lean 4.36.0. The only sibling source needed
is the strip packet's `DiagonalStripVisits.lean`.

For any starting time and **any initial board**, not just finite support,
a window of moves in a rectangle of D columns and H rows must leave it
by elapsed time

    D H (4 (4D+1)^ceil(H/2) − 4).

This is `window_escape`; `Box.local_time` gives the factor in parentheses
for visits to one cell. Thus for fixed axial width the worst-case bound
on time is polynomial in length. No horizontal drift is assumed.

At each cell a turn uses one horizontal and one vertical port. Count both
the incoming and outgoing directions at turns before n. Counts at opposite
ends of one edge match up to initial and terminal arrivals (`port_balance`).
The arrival axis is fixed by parity and the colors alternate, so one of
the two color classes must always touch the east or north edge. Hence

    west ≤ east + 2 north + 1.

The coefficient of east is **one**. Running the inequality from right to
left therefore incurs additive loss along each row. Bounding north ports
by visits in the row above gives a polynomial estimate by induction on
the number of rows. In fact `Walls.polynomial` requires only a bound K on
visits to the north and east sides; the run may enter and exit elsewhere.
For a closed box use a half-turn where needed to reach the nearer horizontal
wall.

Keeping both port counts gives another useful bound. If there is no path
of r northeast lattice steps from p through cells each visited more than K
times, `geometric` shows

    visits(p) + 8 ≤ 2 (K+4) 3^r.

These are geometric paths in the visited set, not necessarily consecutive
steps of the ant. This improves the exponential base in a direct two-neighbor
visit charge, and permits an irregular barrier rather than a full diagonal
at one depth. See also `hot_path_of_many_visits` and `Walls.geometric`.

Polynomial escape alone does not imply linear speed or periodicity in an
axial strip. These estimates do not exclude arbitrary-width axial tails.
