# Combining independent axial wall-budget certificates

These Lean 4.36.0 theorems are solver-independent implications.
For a two-cell east word of height D, count the bottom B+1 and top
U+1 positive transverse cuts using any already verified abstract
streamed closures. The residual cuts contribute at least twice their
number minus one. The total available one-direction traffic is P/4,
which is odd for two-cell axial drift.

* `cap_pair_frame` in the source namespace
  `LangtonsAnt.AxialRails` is the general ledger (import `AxialCapPair`).
* For a five-cut lower cap 14 and a three-cut upper cap 21, the
  resulting physical tests imply axial period ≥156 and D-price
  `8D+84 ≤ P`. The only canonical P=156 wall splits then are
  (15,2,22), (15,1,23), and (16,1,22).
* A lower six-cut exclusion at cap 17 and the same upper exclusion
  would imply axial period ≥164. Increasing the lower exclusion to 19
  would imply axial period ≥168. These thresholds are explicitly
  conditional in this packet.
* No existence or standalone validation of these budget exclusions
  is asserted here. Numeric closures belong in independent artifacts.

Run `bash check.sh <absolute-precompiled-LEAN_PATH>` with the earlier
`TwoAxialSaturation`, `NinePeriod`, `Clock42Verified` and transitive
dependencies. No Mathlib.
