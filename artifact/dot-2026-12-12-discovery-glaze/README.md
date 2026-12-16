# Extending the exact discovery tariff to 7/11

Import `SnowGlaze`, namespace `LangtonsAnt.Oblique.Clock.Snow.Glaze`.
Write V(n) for distinct sites queried at times [0,n), W(n) for
those initially white and B for the initial number of black sites.

* `bound` on arbitrary colorings: 10 W(n) + V(n) ≤ 7 n + 23.
* `endpoint_exact` on finite starts: the maximum of 11 V(n)−7 n
  at any fixed B is 21 if B=0 and 10B+23 otherwise.
* `fixed` and `attains`: for 3q≤5p and 11p≤7q the exact maximum
  of q V(n)−p n at each B is

      (6q−8p)B + (7q−8p if B=0, otherwise 4q−3p).

* `affine`: throughout this range, q V(n)≤p n+aB+b is universal
  precisely when 6q≤8p+a, 7q≤8p+b and 10q≤11p+a+b. At 7/11
  this becomes a≥10, b≥21 and a+b≥33.

* `frontier`: for the rail coefficients 8p+a=6q and 3p+b=4q
  themselves, this is exactly the full admissible interval of slopes.
  Above 7/11, the three-mark `tripod` at n=16 has V=15 and W=12
  and violates that proposed bill. This does not by itself rule out
  larger intercepts or larger per-mark prices.

All extrema refer to finite observation times, not a limiting
rate of one fixed orbit.

## Certificate

A fresh white query earns 11 and a fresh black query 1.
The empty-history opening has credit 23. Each of 132 rows is
checked by kernel reduction, including the allowable suffixes
on each edge. A row charges a guaranteed revisit only after
checking an actual first-return cue. There are 24 distinct
nonempty cues, of lengths 4 to 24. A cue of length d accounts
for the readings on [n−d,n) and forces a revisit at n.

The empty-board improvement to 21 uses the separate 8V≤5n+16
bound and integrality. Combining at 5/8 and 7/11 with nonnegative
weights 7q−11p and 8p−5q interpolates the new range. The sharp
examples remain the blank opening n=8 and the odd rail n=8B+3
for positive B.

Run `bash check.sh` for manifest verification, Lean 4.36.0 replay
and the axiom audit.
