# Near-axial integer strip widths, without a periodicity assumption

Namespace `LangtonsAnt.NearAxis`. Let `f(x,y) = a*x + b*y` for **any**
integer coefficients, and put A = max(|a|,|b|), B = min(|a|,|b|). Every
suffix of every finite-support ant run has two queried positions whose
levels differ by at least

    E = max(11 A − 19 B, 10 A − 10 B, 9 A − 6 B) − gcd(2 A, A+B).

This is a difference of levels, not the number of occupied levels.
No primitivity is required. The result is most useful when A > 3 B:
then the lower bound is at least 7 A and strictly improves on the
7 A − gcd(A,B) estimate for consistent words in its original domain.
For example normals (4,1), (8,1), (10,1) give 29, 69, 90, respectively.
For (1,0) it recovers 10, excluding confinement to ten consecutive columns.

* `separated_envelope` supplies two actual queries at times ≥ T. Their
  order is unspecified. The same pair rules out every placement of a
  strip with width below E on that suffix.
* `strip_width`, `escape` and `separation` use the symmetric `spread`
  function. `envelope_le` proves E ≤ spread. The escape conclusion
  means arbitrarily late violations, not eventual permanent exit.
* `highway_span` and `consistent_span` give witnesses within one period
  for a normal orthogonal to the drift. The word need only satisfy the
  existing finite `ConsistentWord` conditions. `consistent_width` uses
  drift (b,−a); `combined_width` takes the maximum with the earlier
  estimate. `seven` and `improvement` certify the 3|b| < a comparison.
* There is no claim of a time bound, positive speed, diagonal
  optimality or universal periodicity.

## Why the parity correction occurs

Rotate to a south-unbounded run. With positive transverse coefficient
and nonnegative longitudinal coefficient, put a first excluded cell
(u,Y) just below the lower strip level L. To enforce a prescribed
checkerboard parity p write u = p + 2k + Y. The level at this cell then
has free coefficients 2a and a+b. The existing fresh-wedge placement
lemma lets Y be arbitrarily negative while hitting a level in
[L−gcd(2a,a+b),L). Negating the transverse coordinate only in this
geometric calculation handles the opposite slope; no reflection
symmetry of the ant is used.

If U−L < (H+1)a − (D−1)b − gcd(2a,a+b), all queries in the D-row
slab below that launch height lie within one H-column aperture. This
contradicts the aligned white barrier for (H,D) = (10,20), (9,11)
or (8,7). Unboundedness and quarter-turn rotations remove the need for
a prior direction assumption. No new large certificate is needed.

## Replay

Use Lean 4.36.0 and an absolute colon-separated prerequisite path with
`AxialEight`, `TenProof`, `Structural100FreshWedge` and their transitive
dependencies (including all generated axial certificate modules).

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script checks eight modules in a fresh directory with fatal warnings
and compares the 28 public theorem axiom reports against `axioms.txt`.
