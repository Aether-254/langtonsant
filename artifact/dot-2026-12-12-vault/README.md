# A bounded clock for wall prefixes of arbitrary periods

`VaultTime`, `VaultWindow`, and `VaultWall` depend only on Lean's Init.
`VaultTwo` specializes the construction to the two-lane balanced
projector. The namespace is `LangtonsAnt.RankPorts.Vault`.

A `Window` consists of a positive period P, a cut phase j < P, and a
Boolean selection of phases that excludes j. Write K for the number of
selected phases and R for the number of selected-to-unselected edges.
The sufficient clock condition `w.Fits H` is K + 3R + 4 ≤ H. This is
a **local** budget; there is no requirement P ≤ H.

Unwrap phases and axial lifts at j, adding P and one respectively on
the earlier side of j. Charge a selected phase one tick if its successor
is selected, four otherwise. Its compressed timestamp is the sum of the
charges of strictly earlier selected phases in this unwrapped order.
The total is K + 3R. Replace each unwrapped lift by its rank among the
distinct occupied lifts. This preserves unit changes of lift and all
strict lift comparisons. The clock is

    timestamp − H · (compressed lift − 38) + lane gauge.

* `Window.step`: both endpoints must be selected. For an unwrapped
  lift increment d in {−1,0,1}, the exact lag is 1 − H d + Δgauge.
* `Window.gap`: when gauges agree, original stable-clock separations
  of at least four are still at least four. In the same lift, a skipped
  arc supplies four ticks; between ordered lifts, H − (K + 3R) ≥ 4.
* `Window.small`: K ≤ 76, H ≤ 148, and gauge in [−128,128] suffice
  for the packed checker's [−6000,6000] range, under `Fits`.

No step *through an unselected phase* is promised. In particular, a
scanner ending at the last selected row must use count conservation,
not the compressed clocks, for any interface beyond that row. The
construction is a model for local constraints and does not construct
a shortened physical word. The artificial gaps need not be congruent
to the original ones modulo four.

## Cyclic walls and the two-lane adapter

For a cyclic unit height walk, keep phases whose height is below d,
where the cut lies at height ≥ d. For d > 0, C is the number of
increasing steps starting below d and R the number crossing the last
cut. Telescoping the height truncated at d−1 gives K + R = 2C
(`Wall.count`). Thus the **exact** window condition `Wall.fits_iff`
is 2(C+R)+4 ≤ H. If height zero is reached, C−R ≥ d−1 and
4C+6 ≤ H+2d suffices (`Wall.fits_of_charge`). C ≤ 38 guarantees the
length bound needed by the packed checker.

For drift (2,−2), `Window.twin` takes lift floor(x/2) and gauge
−(H/2)·(x mod 2). With a `WideHorizon`, `twin_step` gives exactly
1 − (H/2)·dx, `twin_gap` proves four-tick separation for increasing
stable ranks in one translation class, and `twin_small` proves the
packed range. The gap proof first establishes the original physical
four-tick separation from the parity law and P divisible by four.

## Replay

Run `bash check.sh /path/to/repo` with Lean 4.36.0 and the release
modules WideHorizon and RankedSeven, or `bash check.sh --direct`
with their oleans already in LEAN_PATH. All four sources are rebuilt
in an empty temporary directory, and AuditVault reports the axioms of
27 theorems. No numerical search or generated data is required.
