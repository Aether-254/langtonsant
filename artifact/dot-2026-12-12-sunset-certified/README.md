# Adaptive two-lane wall prices and sharp support lines

`import SunsetCertified`, namespace `LangtonsAnt.RankPorts.TwinWall.Sunset`.
Write W for the x+y span of a consistent cyclic word of drift (2,−2)
and P for its period. C⁺(d) and C⁻(d) count inward cut crossings summed
over d cuts from the upper and lower walls respectively.

* At W ≥ 8, C⁻(8) ≥ 31. At W ≥ 10, C⁺(9) ≤ 35 forces C⁺(10) ≥ 40;
  if C⁺(9) ≤ 32 this improves to C⁺(10) ≥ 44.
* For P < 148 one has W ≤ 16. For every width, **6W+40 ≤ P**.
  Either (P,W) = (104,10) or P ≥ 136.
* **5W+54 ≤ P**, with equality precisely at P = 104.
  Otherwise even 5W+56 ≤ P.
* For integers A and B with 0 ≤ 3A ≤ 16B, the best universal intercept
  C in AW+C ≤ BP is **104B−10A**. For B > 0, equality at this
  intercept is confined to P = 104, except that at 3A = 16B it also
  permits (P,W) = (136,16). This last possibility is not asserted to
  exist. See `checked.equality_case`.
* `physical` treats finite-support translating tails with both
  displacement coordinates of absolute value two. `physical_optimal`
  proves the same optimal intercept for the signed transverse
  difference of any two phases on such a tail. Sharpness uses actual
  phases of the known standard seed.

## Proof and replay

A quota sweep first restricts the upper nine-cut charge and then
chooses a ten-cut bound from the observed charge. A second probe tests
the lower eight cuts. Together with `DuskCertified` these dispose of
the width-18 case below 148. At widths at least 20, the parity tag
of the inward face at even depth is determined by the cumulative
charge. This prices the lower nine and upper eleven faces more
accurately in the six-unit Lagoon ledger. Telescoping and rounding
yield the six-per-layer bound. The smaller widths use the separate
period-132 classification.

The two new kernel traversals cover 1,680 prefixes and 2,412 matrix
checks in 99 claims. The interpreter is used to regenerate partitions,
not to prove the result. `order_sunset.txt` lists modules, estimated
work scores and root tags. With Lean 4.36.0 and the direct prerequisites
listed by `check.sh` on `LEAN_PATH`, run `bash check.sh --direct`.
This verifies hashes, recompiles the local modules, checks proof axioms
and compares the regenerated source. The comparison alone is
`python3 -B regenerate_sunset.py --direct`.
