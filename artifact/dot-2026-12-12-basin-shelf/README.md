# Shelf: finite cone slopes and exact vertical witnesses at records

Import `BasinShelfReport`, namespace `LangtonsAnt.Basin.Cone.Shelf`.
The signed numerical inputs remain explicit: `Cone.Closed 8 q` for
one sign or `Cone.Checked` for both. This packet reuses their **same**
walk tests, with a localized soundness proof and no new tables.
It does not assume or supply either sign of the separate ten-unit
`Cape.Rebound` or `Cape.Channel.Checked` barriers.

## Finite Lipschitz-or-gap theorem

Suppose the start is strictly west of A. Let N be the first arrival
at B+12. For each **queried site** with time i<N and x-coordinate
in [A,B+12), assume its **initial** color was white. The rest of
the initial coloring is arbitrary. No finite-support, future motion,
or particular starting heading is needed.

Under the two cone inputs, `first_fan` proves at least one of:

* `Fan s N A B`: all poses at times **strictly before N** with
  positions (x,y) and (t,z) and A≤x≤t≤B satisfy
  |y−z|≤t−x+8. Either pose can occur earlier in time.
* `BandGap s N A B`: some **i<j<N** have a common x-coordinate in
  [A,B+12) and vertical distance **at least nine**.

`excess` gives the direct implication for the two endpoints A=x
and B=t. `fan_or_gap` allows the terminal pose to be anywhere at
or beyond B+12, provided the queried initially white condition
covers *all* sites at x≥A before N. `Fresh.same` proves this weaker
queried-only hypothesis suffices by replay against an initially
erased eastern half-plane. `Fresh.band` and `Fresh.copy` transport
the necessary statements without erasing actual repeat colors.

For the single-sign, single-frontier version `first_window`, take
the first X+12 arrival, use A=B=X, and suppose signed height y was
queried in X before N. Either a signed height ≤y+2 was queried in
X−1 before N, or there is a vertical gap ≥9 at two times i<j<N
in one of X,…,X+11. The predecessor is a spatial neighbor, not
necessarily an earlier query than the query at y. The finite tag
argument needs both adjacent poses of a first query; the terminal
x bound makes both of them part of the prefix.

## Exact nine at a tight single edge

`single` uses the full hypotheses of `Cape.Single` and `Cape.Tight`
(maximum axial diameter nine), and the one relevant signed cone
input. If the signed low at X is queried before N and the head at
N is at or east of X+12, the result `Nine` gives i<j<N with common
column in [X,X+12) and distance **exactly nine**. Neither witness
is the terminal pose. No claim is made that both witnesses follow
the low query.

If the low is not known to precede N, `early_or_delayed` and
`delayed` keep the alternative explicit. With both signed inputs,
absence of a pair by N forces all four contacts at signed heights
y+8,y+9 in columns X,X+1 in the prefix, a signed predecessor at
height ≥y+7 in X−1, and signed prefix ranges [y+2,y+9] in X and
[y+1,y+9] in X+1. The two low contacts then occur strictly **after**
N. This is a necessary pattern, not an asserted example.

For a fixed signed `Cape.Records` orbit that is tight, `cofinal`
supplies one of its first deficient ranks arbitrarily far to the
east, with low time t≥T and pair times T≤i<j<N for any prescribed
T. Here N is the **first X+12 arrival after t**; it is not asserted
to be the first such arrival since time zero. Cofinal records are
hypotheses, not asserted to exist.

## Replay

Lean 4.36.0. Run `bash path/to/check.sh .` from the repository root
or run `--direct` with the prior symbolic `BasinConeReport`,
`BasinCapeSplit` and dependencies visible in LEAN_PATH. The script
checks the manifest, rebuilds each module strictly and audits all
declared theorems. Numeric inputs are not needed for this symbolic
replay.
