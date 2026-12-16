# Excluding both wakes for a negative standard tail

Work in `LangtonsAnt.Bilateral.Active.Wakes`. Fix an entrance board u
agreeing, including pose, with the north-facing standard seed on
x+y≤0. There are no finiteness or whiteness conditions above the cut.

The aligned limit of the protected phase-49 samples has two wakes.
`edges` gives the following four **black** rays (m≥3; subtract
(2m,2m) from the listed base):

    base        x−y
    (−3,−1)      −2
    ( 0,−8)       8
    (39,−29)     68
    (42,−36)     78

The guide's indices 6 and 48 are certified white reads at final visits.
They paint both outbound edges permanently, and after the reflected
return they paint both inbound edges too. Each assertion uses a large
enough pre-contact sample for that particular site and the proved
high-side alignment. No claim about every cell between these rays
is necessary.

Suppose a standard tail of the limit starts at canonical time t with
negative x+y drift. Its vector must be (−2,−2) and its canonical heading
north. With D=x−y at t, `outside` proves

    D ≤ −11   or   11 ≤ D ≤ 59   or   81 ≤ D.

Indeed `full_strip` shows that this southwest-directed standard **pose**
lane sweeps both parities at each of its eleven levels, at least from
weight 9 below the canonical origin downward. This uses the 22 checked
ray classes, not just the lane's extreme coordinates. Any one black
ray inside that strip would then supply arbitrarily remote initially
black queries, contradicting the finite active-ink cover for a standard
tail even on an infinite board. The four black edge rays suffice since
all three strips have the same width. `disjoint` is a statement on the
whole strips, and `avoids` on every actual position from t onward.

The existence of such a tail is not assumed outside the stated
implications; the finite-board highway conjecture is not used.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveAlign` and its dependencies. Both modules are rebuilt and
all 16 theorem axiom reports compared exactly.
