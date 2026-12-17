# One extra contact for unrestricted repeat budgets

Import `SnowSpill`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Spill`.
Write H(B,R) for the longest horizon [0,H) with at most R
repeat queries among starts with exactly B initial marks.
All coefficients are natural.

## Main theorem

Assume **5q ≤ 2p**. To verify qH ≤ aB+pR+C on all B,R,
`one_contact` proves it is necessary and sufficient to verify

1. the same inequality on R ≤ 2B, with the same C;
2. **8q ≤ p+C**, from H(0,1)=8 on the blank start.

Indeed, `outside_iff` prices R>2B exactly by 8q ≤ a+2p and
8q ≤ p+C. The first inequality already follows from the
restricted law (`Price.long`), including the case q=0.

If D is the least restricted intercept, the least unrestricted
one is max(D,8q−p) with natural subtraction (`intercept`,
`least`). In particular `no_extra` gives identical tests on
the entire subdomain p ≥ 4q, since H(0,0)=4.

## Fixed B and ties

For every B, `edge` gives H(B,2B+1)=8B+8. For R>2B this
point maximizes the untruncated score qH−pR. Put
k=R−(2B+1) and e=5R+6B+11−2H. Both are nonnegative by
the repeat restriction and `reserve`, respectively. The exact
doubled loss relative to the edge is

    (2p−5q) k + q e.

Thus `ties` requires and suffices that 5q=2p or k=0, and
also q=0 or e=0. It does not claim that the reserve bound
is attainable at any prescribed positive k.

The argument is symbolic. Run `bash check.sh` for strict
replay and axiom audit.
