# A 26/5 coefficient for diagonal tails

Let W be the difference between the maximum and minimum transverse
coordinate (an occupied band with W+1 levels). No least-period
hypothesis or period cutoff is needed.

* `RayCertified`, namespace `LangtonsAnt.OddTransit.Ray`:
  `period_width` gives **26W ≤ 5P + 36** for a consistent word of
  diagonal drift (k,−k). It also gives the congruence-rounded
  bound **4W + 2q + 2((k−q) mod 2) ≤ P** with
  q = max(3W−14,0) div 5. `physical_width` handles a finite-support
  translating tail in any of the four diagonal directions using
  `DiagonalFrame.Exact` and its sign-appropriate coordinate.
  `difference` applies the bound directly to two arbitrary phases.
* `RayCrest`, namespace `LangtonsAnt.RankPorts.Vault`:
  `ray_width`, `ray_physical`, `ray_difference` give
  **26W + 222 ≤ 5P** for absolute drift (3,3).
* `RayTwin`, namespace `LangtonsAnt.RankPorts.TwinWall`:
  `ray_flank`, `ray_profile`, `ray_flank_difference` give
  **26W + 200 ≤ 5P** for absolute drift (2,2).

These are necessary inequalities. They do not assert existence of any
nonstandard tail or that arbitrary finite seeds eventually translate.

## Proof

Count odd layers of x+y in the normalized orientation. An interior row
of at most seven visits has just two through phases, one in each
direction. Each has its own matched white predecessor in the
translating quotient. Remaining white phases bounce to the same side.
Each of the two row faces is charged according to how many matched
and unmatched whites point toward it, and an alignment bit comparing
the two through lanes. The sum is at most five times the row's number
of visits. Rows with at least eight visits can afford 19 on each face.

Every seam between neighboring interior odd rows earns at least 26.
The low cases use zero or one extra white phase and the matched-phase
constraints of the earlier seam proof. With two extra phases, the only
remaining fee failure would require both rows to contribute both
matched whites and both rows to be nonaligned. In fact nonalignment
of the lower pair already suffices for a contradiction.

The latter exclusion is `Comet.checked` plus `Comet.two_spares`.
The two directed through paths partition six white labels. For each
of four possible row assignments of the two extra labels, Lean
checks 6! orders and 7 splits (20,160 total ordered splits). The
checks use displacement and score differences, guaranteed lane
coincidences, and alternation at the intermediate even row.
`CometCase0` through `CometCase3` are ordinary kernel reductions;
the bridge from real phases to this finite scan is proved separately.

At each wall the remaining face and wall together pay at least 17.
Summing gives the all-diagonal estimate. `Ray.splice` in `RayMass`
instead leaves two outer prefixes to other proofs. At odd cuts d ≤ n,
with a and c units of crossing mass already guaranteed respectively
below d and above n, it gives **10(a+c)+26(n−d) ≤ 5P+24**.
For drift two use the two nine-cut prices 37 and 32; for drift
three use nine and seven cuts, prices 30 and 36. Period congruence
then sharpens the constants. Narrower spans are treated separately.

## Replay

Use Lean 4.36.0. External imports are listed on the `lake build`
line in `check.sh`. With those compiled modules on LEAN_PATH, run
`bash check.sh --direct` to verify hashes, build all supplied modules
in a fresh directory, and audit public theorem axioms.
`RayAll` imports the complete result.
