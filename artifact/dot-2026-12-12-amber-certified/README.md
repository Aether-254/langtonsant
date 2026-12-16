# Sharp slope-six support and a width cap through period 152

Import `AmberCertified`, namespace
`LangtonsAnt.RankPorts.TwinWall.Amber`.
For consistent cyclic words of drift (2,−2), write W for the
difference of the largest and smallest values of x+y. P denotes
a translating period, not necessarily the least one.

## Exact support

* `steps`: 6W + 44 ≤ P. In particular no former contact on
  P = 6W + 40 can occur (`no_contact`).
* For integers 0 ≤ A ≤ 6B the universal inequality AW + C ≤ BP
  holds exactly when C ≤ 104B − 10A. This is `optimal`, with
  sharpness witnessed by the standard seed. `physical_optimal`
  proves the corresponding test for differences of signed
  transverse coordinates on finite-support translating tails
  whose two displacement coordinates have absolute value two.
* At the optimal intercept and B > 0, equality requires
  (P,W)=(104,10) unless A=6B. At A=6B the additional possibilities
  left by `equality_case` are (140,16) or W≥20 with P=6W+44.
  Those alternatives are necessary conditions, not realizations.

## Independent cap and pressure

* `narrow`, `minimum`: P≤152 forces W≤16, so W≥18 forces P≥156.
  `physical` gives the signed, even span cap under the same
  physical hypotheses as above. This does not classify the
  remaining narrower widths.
* For every W≥11 an upper nine-cut charge at most 37 implies an
  upper eleven-cut charge at least 47 (`upper_price`). The
  projection budget is read at eleven cuts before the twelfth
  cut is admitted. Caps at depths 9,10,11 are 37,45,53. Depth
  12 gets cap 61 or 59 according to the parity-specific load.
  The 148-tick projection horizon is not a physical-period bound.
* At W=20+2k, take odd physical layers at depths 10,12,…,W−12
  from the bottom wall. Let E sum max(visits−10,0) there and H
  count those with more than ten visits. `congestion` gives
  6W+44+2E≤P and 2H≤E. At equality, `tight` fixes both wall
  budgets at every odd split of at least 9 and 11 cuts, and
  `endpoints` restricts the lower nine-cut charge to 40 or 41,
  the upper nine-cut charge to 38 or 39 and the upper eleven-cut
  charge to 42 through 45 inclusive.

## Replay

The upper sweep covers 2,877 prefixes and 4,800 matrix checks
in 217 claims packed into 31 modules. `order_amber.txt` records
their order, estimated work and root tags. The interpreter is
used only to regenerate the partition, not to prove the claims.
Each leaf is checked by the ordinary kernel. With Lean 4.36.0
and the prerequisites named in `check.sh` already on LEAN_PATH,
run `bash check.sh --direct` for a clean build, manifest check,
axiom audit and partition comparison. To compare the generated
sources alone, run `python3 -B regenerate_amber.py --direct`.
