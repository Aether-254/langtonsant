# A tilted window and a narrow remaining angular sector

Write d=max(a,b), e=min(a,b), c=d−e and g=gcd(2d,c). Assume a,b
are distinct positive integers. For a finite-support ant ever after
some time in B ≤ a x+b y ≤ B+W, we prove three simultaneous bounds:

    12d ≤ W + 10c + g          (previous tilt packet)
     8d ≤ W + g                (two new directional apertures)
    14b ≤ W + 14c + g          (checked short east detector).

No trajectory is assumed to travel at a specified speed or repeat. When
the exact position and heading repeat up to a tangent translation, these
bounds also apply to an enclosing band of the first period of a consistent
word. The denominator g is the same in all three inequalities because
gcd(2b,c)=gcd(2d,c).

Consequences, in namespace `LangtonsAnt.Oblique`:

* `Tube.costs`, `consistent_costs`: the three inequalities jointly.
* `Tube.uniform_width`: 8W ≥ 97e for all unequal normals.
* `Tube.shallow_width`: if a<b, 3W ≥ 40a. Thus **no shallow slope**
  is possible at normalized width thirteen.
* `Tube.sector_thirteen`: if W ≤ 13e and a≠b, then
  **16/15 ≤ a/b ≤ 5/3**. `Test.anyUnequal_thirteen_iff` restricts the
  entire normalized-width-thirteen existence test to this sector.
  The equal case is diagonal, not an exceptional slanted direction.

These are necessary conditions. In particular the last sector is not
claimed to be attainable or to be empty. The asymmetry in a and b is
intentional: an east passage uses the ordinary ant rule; reflecting it
without complementing the board would be invalid.

## Proof map

1. `WingMachine`, `WingTable`, `WingReplay`, `WingGeometry`:
   place a pivot column z=0 (east view) or z=1 (south view). If
   W+g<8d then the realized relative positions obey
   min(x,z)<y≤max(x,z)+7, because the possible tilt c/d lies between
   zero and one. Here y is a transverse sum level, not the original
   vertical coordinate. Each aperture is open to arbitrary re-entry
   from the west. The reflected south view has the color-complemented
   initial mask. Kernel-checked closed sets of just 264 and 184 waiting
   masks exclude crossing. This proof of `Tube.eight_max` does not
   depend on the short detector.
2. `ShallowTop`, `ShallowBound`: align a fresh east crossing of
   fourteen units (one source and thirteen advance columns) so both
   extreme levels have vertical arrival axis. The top level cannot be
   hit on its white first visit. The prior position is in the same
   column, so no further west lookback is needed. The remaining eleven
   units of span force an exact standard (2,−2) tail by the existing
   finite detector, contradicting tangency for a≠b. Both signs of the
   tilt are covered. The necessary bound is 14b ≤ W + 14c + g.
3. `ShallowSector` uses divisibility of g into both 2e and c to
   improve the ratio bounds. `ShallowCertified` discharges the only
   outstanding detector interface with the previously checked
   `WidthTen.Certified.nonstandard_thirteen_column_gap` theorem.

## Reproduction

After compiling the certified short-window packet, run

    bash artifact/dot-2026-12-12-sector/check.sh "<short-window-path>"

where the argument is the colon-separated **absolute** Lean search path
for `ShortWindowCertified` and its transitive dependencies. Use Lean
4.36.0. The script checks this packet and the earlier strip, effective,
oblique, shapes, tilt and original barrier files in a fresh directory.
Only for the last application and audit does it add the precompiled
short-window path. Its 24 axiom reports must match `axioms.txt` and
use only subsets of propext, Classical.choice and Quot.sound. The
optional `python3 wing_mask.py` reproduces `WingTable.lean`; the
generator is not trusted. Run `sha256sum -c SHA256SUMS.txt` here to
check file integrity.
