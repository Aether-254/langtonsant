# From forward prices to unrestricted inverse prices

Import `SnowShoreCompare` (which imports `SnowShore`), namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Shore`.
All coefficients are natural, with natural subtraction truncated
at zero. For exactly B distinct initial marks, let H(B,R) be the
maximum horizon with at most R repeat queries. The predicate
`Whole q a p C` prices **all** B,R, not only R ≤ 2B:

    q H(B,R) ≤ aB + pR + C.

## Exact bridge

`whole_iff` says this holds iff q ≤ p and the forward price

    p V ≤ (p−q) N + aB + C

holds for all such initial states and all N. Here V counts
distinct queried sites in [0,N). Use the actual R=N−V in one
direction, and the exact repeat count at the longest feasible
horizon in the other. This preserves C.

Assume now **5q ≤ 2p**. This implies q ≤ p and is exactly
what is needed for 3p ≤ 5(p−q) in the forward price.

* `exists_iff` and `unrestricted_iff_restricted` show that the
  existence of a uniform C agrees with the restricted problem:
  q=0, or both 2q<a and either 8q<a+2p or
  (8q=a+2p and 4p≤11q).
* `accept_iff`, `threshold`, `absent`, `optimal`: use
  `Winding.Skyline.accept (p-q) p a C` and
  `Winding.Skyline.least (p-q) p a` verbatim. There is no second
  inverse search and no numerical evaluation in the proofs.

## Closed forms

Assume **all three** 5q ≤ 2p, 4p ≤ 11q, 8q ≤ a+2p.
The exact least intercepts are

* unrestricted: `broad q a p = max (8q−p) (11q−p−a)`;
* restricted: `narrow q a p = max (4q) (11q−p−a)`.

On exactly this common domain, `same_cost` and `same_prices`
give equality of the least intercepts, equivalently agreement at
every proposed C, **iff q=0 or a ≤ 3q**. When q>0 and a>3q,
`separates` gives a specific extra contact: H(0,1)=8 on the
blank start violates the restricted intercept. R=1 is outside
the restricted range at B=0.

Run `bash check.sh` for strict replay and axiom audit.
