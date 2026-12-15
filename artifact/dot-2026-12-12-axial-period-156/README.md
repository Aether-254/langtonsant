# A positive axial translating period is at least 156

Lean 4.36.0, no Mathlib. Import `AxialPressureCertified`.

* `HighwayFrom.axial_period_ge_156` and `ConsistentWord.axial_period_ge_156`
  exclude every smaller positive axial period for finite-support starts
  and consistent read words.
* `HighwayFrom.axial_candidates_below_168` leaves only 156 and 164,
  both of which would drift two cells per period. This is not
  an existence claim.
* At 156 the orbit must have transverse span exactly nine, i.e.
  exactly ten rows (or columns). Both extremal heights are hit in
  the first full period. In the canonical east word, the bottom five,
  center one and top three cuts can share the 39 northbound moves
  only as `(15,2,22)`, `(15,1,23)`, or `(16,1,22)`.
* At any period, an east two-cell corridor of span D has cost at least
  `8D+84` (both wall packs apply once D ≥ 8; actual words have D ≥ 9).
  The previous independent 42-clock eliminates four-cell and larger axial
  displacements below 168.
* `AxialCapPair` is a generic composition lemma for independently
  validated wall certificates. Its stronger thresholds remain conditional
  on the extra cap hypotheses and are not conclusions of this release.

## Replay
Run `bash check.sh <absolute-colon-separated-dependency-paths>`.
The dependency paths must include the earlier `AxialPressureClock`, `AxialBudget156` from axial-cap-pair, `TwoAxialSaturation`,
`NinePeriod`, `Clock42Verified`, `AxialNineCertified`, together with
checked `AxialRailBottomFourteen` and `AxialRailTopTwentyOne` and their
transitive dependencies. The wall packs generate sources with pinned
SHA-256 digests and check the generated closures inside the kernel.
