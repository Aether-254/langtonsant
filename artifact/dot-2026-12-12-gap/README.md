# A rational gap above width fourteen

Let a,b be positive, unequal integers, e = min(a,b), and c = |a−b|.
Any finite-support orbit eventually confined to B ≤ ax+by ≤ B+W
satisfies **5W ≥ 72e**. Thus the lower bound on normalized width is
14.4, not only an integer exclusion at 14.

At equality the only possible triples (a,b,W) are positive multiples
of (5,6,72) and (17,15,216). Neither is asserted to exist. At normalized
width ≤ 15 there are also two narrow necessary sectors:

* a < b:  a/8 ≤ c ≤ a/2;
* a > b:  b/12 ≤ c ≤ b/3.

`Tube.rational_gap`, `Tube.equality_gap`, `Tube.sector_fifteen`
and `consistent_rational_gap` expose the bounds in the orbit and word
settings. They do not settle the diagonal case.

## Kernel argument

* `GapTriangle` checks only 28 masks, packed into five columns with
  heights 2,2,3,4,5. Before the first low visit and the first eastern
  record the only external entrances into this region are three
  southbound ports. `GapTriangleReplay` proves this geometry and the
  step-by-step embedding. If the first low hit is in the region it
  must be in its westernmost column.
* `GapDetector` shortens the floor of the asymmetric east detector.
  Let Y have vertical parity. Start west of X−5 with a white half-plane
  from X−5. Up to any observed reach of X+17, require the lower weight
  bound Y only from X−6 through X+11, and the upper bound Y+14 only
  from X through X+17. Then `Gap.finite` produces an embedded seed
  by that time. A putative first low at height Y must turn west through
  the observed floor unless it falls into the excluded triangle.
* `GapRims` and `GapResidues` force both rims of any nonstandard
  span-fourteen passage in separate **18-column** intervals; the lower
  interval starts six columns earlier. They transfer to periodic
  residue covers and phase counts without assuming least period.
* `GapPlacement` slides this detector to the appropriate phase for
  each sign of the tilt, always facing east. `GapPrice` gives
  16b ≤ W + (23 if a<b else 11)c + gcd(2b,c). The wall-endpoint
  bounds in the other direction meet these at 5W ≥ 72e in both cases.

## Reproduction

Use Lean 4.36.0. Pass an absolute colon-separated LEAN_PATH containing
`TwelveAsymWindow`, `WallCertified`, their generated modules and
all transitive dependencies. Give an empty build directory. No new
large enumeration or external solver is required.

```sh
bash check.sh "$prior" /absolute/path/to/new-gap-build
```

For only the finite-passage and rim results, `GapTriangle` through
`GapDetector`, `GapRims` and `GapResidues` require the asymmetric
detector and `TiltTests`, but not the wall-endpoint computation.
