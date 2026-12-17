# Decidable least discovery-price intercept throughout 3q ≤ 5p

Import `SnowSkyline` in namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Skyline`. With all
parameters natural, V distinct queried sites in [0,N) and B
initially black sites, decide whether qV ≤ pN+aB+C for every
finite initial state and N. The results below assume 3q ≤ 5p.

* `accept_iff`: the executable Boolean `accept p q a C` is
  equivalent to the universal law. `active_iff` gives the same
  verdict for arbitrary boards, counting only queried marks.
* `counterexample`: on rejection, `challenge` gives a consistent
  tape of length at most `horizon p q a C`. Its finite seed has
  no duplicate or unqueried marks, is local to radius half the
  tape length rounded down, and violates the proposed bound.
* `absent`, `threshold`, `optimal`: `least p q a` returns none
  exactly when no intercept works, otherwise precisely the
  least natural intercept.

For q ≤ p there is no search. If q>p and 11p ≤ 7q, use three
arithmetic tests coming from the train, blank and notch. For
7q < 11p with p < q, failure of either necessary strict slope
test also bypasses the search. Actual counterexamples on these
branches remain available via `horizon_iff`: the respective
bounds are 0, max(11,8(C+1)), the all-fresh spiral horizon,
or 8·budget(3p+C+1)+3 from the ratcheted rail.

In the remaining strict branch let K be `Weave.cost (4p−1)
(4(q−p))`. Applying the interpolation bound to four copies
of the prices minus one unit of repeat price and one of ink
price shows every violation satisfies

    R+B+4(C+1) ≤ K,    3N ≤ 8(R+B)+17,    R=N−V.

Therefore `cut p q C` is 0 if K < 4(C+1), otherwise
floor((8(K−4(C+1))+17)/3). It suffices to use C=0 when
computing the least intercept. The existing finite read-word
checker ensures these are finite algorithms, not claims of
practical search cost. No exhaustive run is required for the
proof.

Run `bash check.sh` for a strict replay and axiom audit.
