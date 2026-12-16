# A shorter finite price check through 4/5

Import `SnowTelescope`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Telescope`.

All coefficients p,q,a,C are natural numbers. Write V for the
number of different sites queried in [0,N), W for the initially
white ones, R=N−V, and B for a budget covering V−W.

The new decision interface assumes **4q≤5p**. It reuses exactly
the finite word consistency, replay and maximum theorems of
`Fare.Word`; no enumeration is performed in this packet.

* `accept_iff`: `accept p q a C` is true exactly when
  qV≤pN+aB+C is universal on finite boards with B the size
  of the initial support. By `Fare.active_exact` the same
  verdict holds for the exact active budget on arbitrary boards.
* `counterexample`: if the verdict is false, `challenge`
  returns a word. Its canonical finite seed violates the price,
  has no duplicate marks, uses only queried marks, and all its
  marks lie within half its length rounded down of the start.
* `optimal` and `absent`: `least p q a` returns exactly
  the least working intercept, or none if it does not exist.
* `reduced` proves the new cut is never larger than the older
  one. `agree` and `agree_least` prove the verdict and optimum
  unchanged throughout the previous domain 13q≤16p.

## Why the search is finite

If q≤p the answer is immediate. If q>p and a≤2u with u=q−p,
a previously proved all-fresh spiral rules out every intercept.
The decision can reject directly; the counterexample search in
this case uses the existing spiral horizon.

In the remaining case, let d=`Quarter.offset (2*u)`. For
**every** violation, `SnowTelescopeBound` proves

    B+2(C+1) ≤ d,    4R+2B < V,    7R ≤ 2B+14,
    21N ≤ 72B+231.

The first inequality comes from doubling the price with only
4u+1 as the ink coefficient. The strict discovery inequality
and 3V≤5R+8B+17 give the rest. These bounds apply also on
arbitrary boards when only the active marks are charged.

Thus the cut is zero if d<2(C+1), and otherwise

    floor((24(d−2(C+1))+77)/7).

The finite decision is a computability result, not a claim
that an exhaustive binary-word search at the bound is cheap.
Run `bash check.sh` for strict replay and axiom comparison.
