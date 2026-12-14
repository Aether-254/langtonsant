# An analytic ledger on adjacent diagonal layers

Let the transverse band be `B ≤ x+y ≤ B+2r`, with `r>0`,
and follow the advance coordinate `λ=x−y`. The exposed pair
is `λ=L,L+1`, with `L=2X−B`. Initially all cells at `x≥X`
are white, the start has `λ<L`, and
`(B+1) % 2 = axisParity s`.

For a completed prefix returning to `λ<L` without exceeding
`L+1`, `Passage.ledger` determines each east-arrival count
exactly from the endpoint bits on the two layers. Their weighted
sum is an integer rank that strictly increases when there is a
new east arrival between consecutive completed prefixes.
`Passage.capacity` bounds total east arrivals at `3r−2`, and
`Passage.dwell` bounds the total visits to the pair at `5r−2`.
Equality in either bound pins down the same endpoint bits.
There is no claim that the equality pattern is reachable.

`Advance.capacity` allows the first reach of `λ=L+2` and
bounds arrivals at `3r−1`. The corresponding bounds at span
fourteen are 19 arrivals and 33 pair visits for a completed return,
and 20 arrivals at the first advance. These numbers count the
diagonal interface, not the vertical-column interface of Trio.

No numerical table is needed. Import `DiagonalPassage`. With
Lean 4.36.0 and the release's `LangtonsAnt.olean` on the
module path, replay with `bash check.sh "$prior_olean_paths"`.
