# Three-bit continuations of eastern wall exits

For a finite-support ant eventually confined to

    B ≤ ax + by ≤ B+W,  a,b>0,  a≠b,

**15W ≥ 218 min(a,b)**. Equality requires a positive multiple of
(17,15,218). In particular, at 2W ≤ 29 min(a,b) a positive normal
must be diagonal. For a<b the new result is stronger: **3W ≥ 44a**;
equality would require (6,7,88) or (9,11,132), up to scale. These are
necessary conditions, not existence claims. This says nothing about
the unsettled diagonal width-fourteen problem.

Import `PinnacleCertified`. The main statements are
`Tube.shallow_pinnacle`, `Tube.pinnacle_gap`, `Tube.pinnacle_equality`
and `consistent_pinnacle_gap` in `LangtonsAnt.Oblique`.
Neither a primitive period nor coprime coefficients are needed.

## Proof

* Stop at the first exit from the eleven-level band to the right of
  the cut, including one column to its west. The existing eastern
  dictionary supplies the non-timeout and west-return properties.
  The new test is supplementary: accepting a zero fuel counter does
  not by itself certify a trajectory.
* For every admitted launch either a wall hit lies in the shortened
  range through column 7, or a vertical upper exit in column 8 has
  the required three bits. They are bits 87, 76 and 75 of the
  *pre-turn* tape, with test `87 && (!76 || 75)`. The cell under the
  ant changes once in the turn. Unvisited cells above the band are
  still white. From this situation the genuine ant visits relative
  (column, weight) = (8,12) in seven steps or (9,13) in ten steps.
* Those two positions lie above the respective local roofs. This
  shortens the cap by one without constraining any later trajectory.
  With c=b−a>0 the new price is 14b ≤ W+10c+gcd(2b,c).
  Combining this with the gap and crown prices gives 3W ≥ 44a;
  the opposite direction uses the previously certified wedge.
* Python emits only a partition of 117,907 existing dictionary rows.
  Each of the 302 chunk modules uses Lean kernel reduction on blocks
  of at most 32 rows. A covering proof links every block to the
  original dictionary. No simulated output is imported as an axiom.

## Reproduction

Lean 4.36.0, Python 3 (standard library), bash, sha256sum. Supply
an absolute colon-separated LEAN_PATH containing `WedgeCertified`
and all of its dependencies, including the original `RosterDictData`
and generated eastern dictionary modules. The build directory must
be empty.

```sh
bash check.sh "$prior_lean_path" /path/to/empty-build
```

The script checks source hashes, regenerates the partition, compiles
serially with warning-as-error and compares the axiom audit verbatim.
