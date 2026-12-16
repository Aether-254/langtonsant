# Exact placement of disjoint outward highway strips

Use `LangtonsAnt.Bilateral.Hairpin.Placement`. Choose a quarter-turn
q, two **ordered absolute** strip minima L and R, bridge length T,
and the two least positive-period pose clocks A and B. The common
outward motion per 104 steps is q applied to (−2,−2). Apply q's
inverse to absolute positions and take y−x; the two outward tails
must then occupy L..L+10 and R..R+10, respectively. All levels
of each interval are visited arbitrarily late.

For |R−L| ≥ 11, the necessary and sufficient conditions are

    A ≤ T,    B ≤ T,    A + B ≥ T + 3,
    |R−L| odd,    |R−L| ≤ t + 7 + (t mod 2),    t = A+B−T.

`finite` proves this for finite-support starts; `arbitrary` gives
the same result without any support restriction. `replace_finite`
retains the specified q, L, R, T, A and B, not necessarily a
particular board, starting pose, longitudinal position or phase.

To arrange the signed order, take a core whose two minimum clocks
are both t. If needed, exchange its ends by **time reversal**,
not a spatial reflection. The involution `reverseC` flips the
head square and reverses the outgoing direction. `backtracks`
certifies the transformed state, heading and complemented read at
each reversed cut, even after a quarter-turn and translation.
Relocate the resulting core to the requested bands. Only then
pad by T−B on the left and T−A on the right: the two final clock
labels stay in the requested order.

The second clock starts at `reverseC (run s T)`. The statement
does not classify overlapping strips or general finite-seed
capture.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`HairpinWeave` and its dependencies. Both local modules are
rebuilt and the 11 theorem axiom reports compared exactly.
