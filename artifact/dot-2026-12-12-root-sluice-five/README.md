# An exact correction for a five-transition pair of observations

Import `QuietRankFive` and open
`LangtonsAnt.BlackCountBound.Sluice.RankFive`. With Lean 4.36.0
run `bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietRankUnion` and its transitive dependencies. It rebuilds
in a fresh directory and compares all public theorem axiom
reports. Verify the sources with `sha256sum -c SHA256SUMS.txt`.

## Observations

Fix any board, with the reference at time zero. Observe the
**complete lists** of sites differing from that reference at
times a and z, the two head positions and the four-phase clock
origin (initial coordinate parities and initial heading axis).
These are the inputs to the two-view profile U of `QuietRankUnion`.
Use just that pair here: additional centers can change its value.
`determined` proves dependence on the specified data.

For z=a+5, let p be the head at a. Let C be its hue, the pair
of coordinate parities. Set B to one precisely if **both**:

1. p is absent from the difference list at a.
2. The numbers of differences of hue C at a and a+5 are equal.

Otherwise B is zero. This is `fee`, equivalently `extra` applied
to the earlier head and the two lists. The compared lists in
condition 2 need not contain the same sites.

## Exact statements

* `interior_sum`: on each of snapshots a+1,…,a+4, the true
  Hamming distance from time zero is exactly U(i)+B.
  `inside_iff` characterizes strict underestimation.
* `corrected`, `through_five`: the endpoints themselves need no
  correction. Every snapshot on an inclusive bracket of at most
  five transitions is recovered by adding B only at strict
  interior times of a five-transition bracket.
* `total`: the area on [a,a+6), six snapshots, is the two-view
  union bill plus 4B. This formula does not aggregate extra
  views or double-count endpoints of adjacent brackets.

Only C can repeat in the five transitions. Its true mass and
the profile load are each constant throughout the four interior
snapshots. The earlier true count rises by one iff p was not
already a difference. In this case no stamp can end directly
after the earlier center, so its load is retained into the
interior. The two endpoint counts, unit changes and upper
bound by their maximum leave exactly the correction above.
If p was already a difference the first query erases it and
the uncorrected rule is exact, even when the endpoints tie.

## Witnesses and limits

`ridge_data`, `trough_data`, `examples` use finite seeds and
a=4. In both, the two queries in C are at different sites. The
hue counts are 1→2→1 and 1→0→1 respectively: only the first
needs correction. `blank_repeated` checks that the blank-board
example at a=0, where the two queries coincide, is repaired too.

This recovers Hamming distances, not the intervening boards.
No optimality claim for all possible decoders or longer gaps
is made.
