# Seventeen-unit directed seams for two-lane diagonal words

Entry point: `HarborCertified`. For a consistent cyclic word of
period P with drift (2,−2) and span W in the x+y direction,

    17 W + 88 ≤ 3 P.

This is stronger before rounding than the corresponding Shore bound
when W > 16 and the Tide bound when W > 24. It is a necessary condition;
there is no claim of attainability or of existence of a new highway.

* `LangtonsAnt.OddTransit.Harbor.parity_seam` gives a two-lane seam
  invariant. On each low odd row a white bounce has equal input and
  output sides. For lane zero, the parity of their total count on one
  face is therefore the bit telling whether the two transit visits are
  in different lanes. Crossing a cut adds the whole face weight modulo
  two, because one of its two ports swaps lanes. Consequently the
  two odd rows' facing sums e+m+z agree modulo two, with e the number
  of spare whites, m the number of matched whites and z the alignment
  bit. The argument also proves a parity transport rule on arbitrary
  rows, without the low-visit assumption.
* The directed case (1,1,1) below (0,2,1) is impossible. The five-slot
  Spark checker, now restricted to four active white visits, leaves
  just two families of paths. The first contradicts the mandatory
  color reversal after a minimal score gap in the middle row. The
  second affords eight units of combined gap for two predecessor
  obligations which cost at least sixteen.
* With these two facts, the previous Tide and Shore seam lower bounds
  support a directed tariff: both faces together cost at most three
  times the visit count, and each seam earns at least seventeen units.
  The upward tariff can be restricted to [3,13]. The existing 9+9 wall
  estimates supply 37+32 units; telescoping the uncovered interval
  gives the stated bound.
* `LangtonsAnt.RankPorts.TwinWall.harbor_flank` is the consistent-word
  theorem. `harbor_profile` and `harbor_flank_difference` transfer to
  a finite-support translating tail with both displacement coordinates
  of absolute value two, choosing its signed transverse span.

Run `LEAN_PATH="$prior_olean_paths" bash check.sh --direct` here
with compiled prerequisites on the absolute search path. This verifies
the manifest and compiles the seven files
in order with warnings treated as errors, and audit the public axioms.
The script lists all direct imports from the previously verified
packets. The final module imports the existing numerical certificates;
a very low memory limit may prevent loading them.
