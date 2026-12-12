# Exact second-moment evolution on translating tails

For any additive integer coordinate f, let Q(t) be the sum of
f(p)² over black cells p at time t. Along a tail with period P,
drift v and net black population growth g, the exact third
finite difference is

    Q(t+3P) − 3Q(t+2P) + 3Q(t+P) − Q(t) = 2g f(v)².

This follows directly from translating the impulse on each
visited cell: a shift adds the linear first-moment term and the
population growth term to the raw squared-coordinate moment.

`square_moment_cubic` gives the exact division-free Newton expansion
on each fixed period phase. On the standard highway g=12, so
the third difference is 96 in each original coordinate.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0
and compiled `BlackMoment` and its dependencies.
