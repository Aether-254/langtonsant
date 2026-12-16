# Loop turning and the two seams of chronological erasure

Import `SnowLoopSplice`. Namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Path`.

This is a path lemma, not an assumption that the erased path
remains a Langton orbit. A path consists of unit steps in the
four coordinate directions, alternating axes; bits encode its
quarter-turns. The initial bit need not correspond to any
specified incoming edge.

* `Loop.four`: if the n+2 queried vertices form a simple cycle
  (the next position equals the first, and the initial bit
  agrees with the closing turn), the signed turn sum is ±4.
  The proof cuts immediately after an extremal horizontal
  edge. One chord stays below the axis and has no crossings;
  the crossings of the other telescope. No continuous winding
  theorem is used.
* `knot_or_simple`: otherwise the first repeated query at
  j=i+n+2 cuts out a simple loop [i,j). `Knot.closure` puts
  the correct turn at the start of that loop. `Knot.remain`
  keeps [0,i) and [j,N), retuning the single surviving join.
  Both outgoing axes agree by the checkerboard invariant.
* `Knot.seams` computes the exact correction to the sum of
  turns on the two resulting paths. If the two original
  departures agree, neither sign is changed. If opposite, both
  signs are negated. Therefore the correction is 0 or ±4.
  `Knot.seam_cost` gives the conservative one-cut signed loss
  in {0, ±4, ±8}, including the loop itself.

The last position after the N queries plays no role. The seam
result does not assume alternation of successive reads at a
site. Run `bash check.sh` for strict replay and axiom comparison.
