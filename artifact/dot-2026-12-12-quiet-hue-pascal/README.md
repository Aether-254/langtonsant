# Binomial and ballot bounds for the Hamming decoder

Import `QuietHuePascal`, namespace
`LangtonsAnt.BlackCountBound.Sluice.HuePascal`. With Lean 4.36.0,
run `bash check.sh "$LEAN_PATH"` using absolute compiled paths for
`QuietHueBallot` and dependencies. It checks all source modules in
a fresh directory and compares all public axiom reports. Verify
files with `sha256sum -c SHA256SUMS.txt`.

The clock, decoder and observations are those of `QuietHueBallot`:
time-zero parity pair and heading-axis bit, times a,n,i, and four
difference counts at each endpoint a,a+n against the fixed board at
time zero. The bracket has n transitions and n+1 snapshots. No
endpoint poses, site lists or turn colors are given.

## Exact cost per observed pair

For one hue let x and y be its endpoint counts and m its number of
slots. The number of ordered ±1 schedules staying nonnegative is
positive iff |x−y|≤m and x+m−y is even (`admissible`). Write
d=(x+m−y)/2 using natural subtraction and floor division. If
x+m≠y+2d the count is zero. Otherwise `reflection` and `exact_ways`
give the exact formula

    w(x,y,m) = choose(m,d) − choose(m,y+d+1).

Here coefficients outside the row are zero. In particular d>m
also gives zero. `observed` substitutes this formula into the
four-factor budget. `bounded` drops the second terms, an upper
bound given just by the product of four binomial coefficients.

## Uniform alphabet

Put c(m)=choose(m,floor(m/2)), q=floor(n/4), r=n mod 4. There
are r hues with q+1 slots and 4−r with q slots, so `estimate`
gives a uniform alphabet of size

    cap(n) = c(q)^(4−r) · c(q+1)^r.

`code` supplies one symbol below this bound valid simultaneously
at every snapshot of an arbitrary ant orbit, with no support
restriction. `capacity` also packages the finite-state interface.

`optimal` proves the bound is the **smallest uniform alphabet for
the relaxed counter model** at any fixed clock, start and length.
For instance `attained` uses x=m in each channel and target y=m
when m is even, m+1 otherwise. The corresponding product attains
the bound in the relaxed model; those observations are not asserted
to arise physically. These are not per-time bit minima, nor an
optimality claim for actual ant trajectories.
