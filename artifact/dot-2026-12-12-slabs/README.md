# Spatial rigidity: local slab cost and oblique tubes

All statements below are in `LangtonsAnt.FinitePassage`. Run `bash check.sh`
from this directory in the release checkout (Lean 4.36.0). No large
single-black certificate builds are needed.

## A local test for eventual periodicity

Let A be on or east of the initial x coordinate. If x(N) ≥ A+2L,
count only visits to columns in [A,A+2L) at times strictly before N.
If a finite-support orbit has **no** periodic tail, then for every D
there is a constant E, independent of A, L and N, such that

    D L ≤ visits([A,A+2L), before N) + E.

Thus arbitrarily wide crossed slabs with bounded average work inside the
slab already force periodicity. Neither time spent waiting elsewhere nor
future visits after the first far-edge crossing are required. This is
`PassageSlabs.slab_bound` (file name followed by theorem name).

Proof: the uniform record-window estimate for a nonperiodic orbit gives a
charge D per new horizontal unit, with additive error C per excursion. At
each cut q, split at the last hit before an endpoint to its east. The last
excursion pays the bound using its length and one copy of C, and charge
earlier progress recursively at the earlier record witness. This yields

    D max(0,x(N)−q) ≤ visits(x≥q) + C visits(x=q).

Stop at the first far-edge hit. If some q in the first L columns has fewer
than D visits, pay at most C D extra; otherwise those L columns already
have D L visits. This proves the claimed uniform bound.

## A purely geometric test

For a finite-support orbit the following are equivalent.

1. A translating tail of positive period with **both** drift components
   nonzero (`NonaxialTail`).
2. Some bounded rational strip with non-axis normal, i.e. |a x + b y| ≤ M
   for some nonzero integers a, b (`ObliqueTube`).
3. In one of the northeast or southeast orders, any two comparable
   positions of the trace have uniformly bounded taxicab separation
   (`ConeBound`).
4. After a fixed rotation, condition 3 holds just **within arbitrarily
   wide crossed slabs** up to their respective observation times
   (`RotatedThinSlabs`). The sign may vary between slabs. The bounds
   concern pairs of observed points, not how often cells are visited.

See `thin_iff_nonaxial`, `cone_iff_nonaxial`, `tube_iff_nonaxial` in
`PassageObliqueTube.lean`. A finite transient can be ignored:
`oblique_strip_translation` in `PassageStripNormal.lean` allows an
arbitrary starting time U and specified bounds lo, hi. Its returned
translation v satisfies the original equation a v₁ + b v₂ = 0, and
the read colors repeat with the same period.

For the local-to-global step, use only the prefix before first reaching
the far edge. A cap of northeast descendants at distance H+1 from each
visited cell in the slab (or southeast after a quarter turn) is then
unvisited. The color-charge inequality controls prefix visits by the
recursion C₀ = 0, C_{d+1} = 4 C_d + 4. One possible uncharged endpoint
is reserved at each depth. Same-column pairs also have bounded vertical
separation, so each column costs uniformly bounded work. Apply the local
slab test. Axial drift cannot survive this condition: deep inside a
sufficiently wide slab, H+1 whole periods fit before reaching its edge,
and an axial pair of that length is comparable in either order.

Conversely any periodic tail with both drift components nonzero gives
a bounded normal form by taking coefficients (v₂,−v₁). A bounded form
controls comparable pairs in the appropriate order, and finite-set escape
supplies a cofinal direction after rotation.

These results do not prove that every orbit has such a slab or strip,
exclude all axial tails, or classify the admissible periods.

