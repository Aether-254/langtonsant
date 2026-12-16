# The two arc prices at a hypothetical singleton phase

Work in `LangtonsAnt.Bilateral.Active.Arcs`. Let a literal singleton
p translate immediately with positive period P and vector v. As in
ActiveSingleton, t is the first blank visit to p and j the unique
white last departure among first-block sites queried again. Then

    time       site
    t          p
    j          p + v
    t + P      p + v
    j + P      p + 2v

The visits at j and t+P are consecutive visits to p+v. Their
positive time difference is divisible by four. In particular j and t
are distinct and have the same parity. Writing M=max(|vx|,|vy|):

* t<j implies 2M≤j−t and j−t+4≤P.
* j<t implies 2M≤t−j and 4M≤j+P−t, hence 6M≤P.

The 4M arc compares p at t with p+2v at j+P. The even-length
premises are proved, not rounded away: twice the x coordinate minus
the horizontal-heading indicator, and twice y plus that indicator,
advance independently by one modulo four. Returning to one position
requires a multiple of four moves, and P is even. Alternating axes
then give exact spatial prices for each even span.

These are constraints for screening a candidate, not a proof that
one exists or a complete exclusion of the early cases.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveSingleton` and its dependencies. Both modules are rebuilt and
all 14 theorem axiom reports compared exactly.
