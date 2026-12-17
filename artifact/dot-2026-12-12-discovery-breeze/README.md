# Exact eventual affine prices supported at length three

Import `SnowBreeze`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Wake.Breeze`. Fix one
starting board of finite support, and let G(T,n) count
first-ever discoveries in [T,T+n).

For **natural p,q,C with 3p ≤ 5q**, `diagram` gives

    (∃ M, ∀ T ≥ M, ∀ n, p·G(T,n) ≤ q·n+C)  iff  3p ≤ 3q+C.

The least intercept is therefore 3·(p−q), with natural
subtraction. The inequality on C remains necessary for
every p,q; sufficiency is not asserted when 5q < 3p.

## Equality on sufficiently late windows

At the least intercept, `contacts` and `strict` give:

* p=q=0: every window.
* p=q>0: precisely windows with G=n.
* p<q: only n=0.
* 3p < 5q and q<p: precisely n=G=3.
* 3p = 5q and q<p: precisely 5G=3n+6.

There are arbitrarily late equality witnesses on this same
orbit (`cofinal_touch`); for q ≥ p one may take n=0. On
q ≤ p and 3p ≤ 5q the doubled loss from the supporting line
splits exactly as

    (5q−3p)(n−G) + (p−q)(3n+6−5G).

The only analytic ingredients are G ≤ n, Windward's eventual
bound and Squall's cofinal three-site bursts. Run `bash check.sh`
for strict replay and axiom audit.
