# Exact discovery prices from the 3/5 line through the 1/2 line

Import `SnowStraitIff` for the laws or `SnowStraitTies` for
interior equality. Namespace
`LangtonsAnt.Oblique.Clock.Snow.Wake.Strait`.

All coefficients p, q, a and C are natural, including zero.
Assume **5q ≤ 3p and p ≤ 2q**. Here p rewards discoveries,
q charges time. In [T,T+n), G counts first-ever discoveries
and D counts those at sites black on the initial board.

The law pG ≤ qn + aD + C is uniform exactly when

    6p ≤ 8q + a

and the relevant additional inequality holds:

| Scope | Additional inequality | Entry point |
| --- | --- | --- |
| Every window, including T=0 | 10p ≤ 13q + C | whole_iff |
| Every positive start T>0 | 9p ≤ 12q + C | positive_iff |
| Regular, T≥3 and T≥M | 6p ≤ 8q + C | regular_iff |

Regular excludes a first positive return to the original
head within the window. M can be chosen arbitrarily. These
three statements hold on any class A containing all finite
starts: use `A := fun _ => True` for arbitrary support or
`A := fun s => FiniteSupport s.board` for finite support.

Prefixes alone have the same test as all windows, even
with the **total** initial mark count replacing D:
`board_iff` uses `Spiral.Price q p a C` on finite starts.
`active_iff` uses an upper bound on queried initial marks
in `Winding.Fare.Active q p a C` on arbitrary boards.
Both predicates take the time coefficient first.

## Attainment and necessity

Interpolate the Wake and Tiller rows with nonnegative
integer multipliers 2q−p and 3p−5q. Conversely, for every
B including zero, a finite even line has D=B with the
following (n,G) values:

* all windows: (8B+13,6B+10), from T=0;
* positive: (8B+12,6B+9), from T=1;
* regular: (8B+8,6B+6), from T=8M+13.

The first two come from `Tiller.contacts` on a seed with
exactly B initial marks. The third, `late M B`, uses a
longer seed with M+1+B marks, of which M+1 have already
been discovered before T. In `necessary`, B=0 forces the
offset; a separately chosen large B forces the linear price.
No one fixed board must achieve arbitrarily long contacts.

For **strict** 5q < 3p and p < 2q, at the two minimal
coefficients a and C in each scope, the displayed pairs
with B=D characterize equality exactly (`whole_ties`,
`positive_ties`, `regular_ties`). These are count
characterizations, not classifications of initial states.

Run `bash check.sh` for strict replay and axiom audit.
