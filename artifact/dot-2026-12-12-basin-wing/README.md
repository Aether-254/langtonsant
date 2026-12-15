# Diameter, not just displacement, from distinct discoveries

Import `BasinWingReport`, namespace `LangtonsAnt.Basin.Wing`.
The claims here use only the earlier six-height result, not a
seven-rate assertion or any outstanding bank check.

## Arbitrary windows and arbitrary boards

Consider N steps from a state s, including the head positions at
times 0 and N. Let V be the number of **distinct queried sites** at
times 0 through N−1. Let C be the number of those that are black in
the board of s, regardless of their color when later queried.
For **any** i,j≤N in either order, put D=‖p_j−p_i‖∞. Then

    6D ≤ V + 16 C + 32.

`window` allows an arbitrary starting time u, taking the board and
all counters from u. `finite` gives a constant uniform in N,i,j for
each fixed finite-support initial state. No assumption is made about
where the two extrema occur; they need not be window endpoints.

There is a stronger geometric correction. If |Δx|≥|Δy|, let Q be
the number of **different x-coordinates** of those C initially black
queries. Otherwise count their **different y-coordinates**. Thus
Q≤C (`projected_le`). The actual bounds in `diameter` and
`displacement` are

    6D ≤ V + 16 Q + 32
    6D ≤ V + 16 Q + 17   when i=0 and j=N.

Here `projected s N i j` selects the axis separately for each pair.
The sharper endpoint formula with short distances is
`six_charge.travel`. Separate theorems `columns` and `rows` allow any
cover of the projected initially black queries and bound the
corresponding coordinate alone. They do not interchange the
two projections and both apply at ties.

## Why the contamination coefficient is not doubled

Turn the signed coordinate to the east, with the earlier marked
point to the west. In a wing of length d from the start, charge
only the **open** interval between them:

    3(d−1)₊ + 2(d−3)₊ + (d−9)₊.

The first arrivals at depths one, three and nine use the same
original board, not the changing board of a later subwindow. A dark
query emits its 1+2·3+9 tickets irrespective of its height. Its
tickets at positive depths come only from columns strictly east
of the starting column, and likewise to the west. The two dark
projections used for payment are therefore disjoint.

When the two marked positions straddle the starting column, there
are at least two additional genuine queries in the starting column
and at least two in the column of the earlier marked position
(`Charge.straddle`). The latter pair follows by axis alternation,
using a preceding or succeeding vertical step and the strict later
position on the other side. These four are in neither open interval.
The two raw deficits of 18 become at most 32. When there is only one
wing, it suffices by itself. In particular the proof never counts a
site solely on the ground that the terminal position is there.

Use `bash check.sh --direct` with the Basin, Basin-rate, Spray, and
Tier dependencies prebuilt, or `bash check.sh` in a checkout exposing
their modules to Lake.
