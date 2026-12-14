# Diagonal width: a pair costs nine, including boundary correction

Import `EmberCertified`. The direct external dependency is `LightCertified`.
The five modules here use no additional numerical search.

For any consistent word of period P with nonzero diagonal drift (k,-k),
let W be max(x+y)-min(x+y), and q=floor(max(W-6,0)/4). In
`LangtonsAnt.OddTransit.Ember`:

* `period_width` gives `4W+2q+2((k-q) mod 2) ≤ P` and
  `9W ≤ 2P+8`. Neither a bound on P nor a restriction on |k| is needed.
* `physical_width` gives the same bounds for every finite-support
  translating tail with nonzero diagonal displacement, in any direction.
  W is the exact transverse span from the specified starting time, not
  the width of an arbitrarily padded strip. `difference` gives the
  linear estimate directly on any pair of tail positions.

For the local argument take k≥2. Call an interior odd row thin if
it has exactly four phase visits. The earlier two-strand certificate
pins down the directions on a pair of consecutive thin odd rows.
`Light.six_four_four` adds a necessary condition: the next odd row
below them, if interior, has at least six visits.

To see this, inspect the even row just under the pair. There are three
south arrivals and three east departures. Any shared phase would be
black and its translating-class white predecessor would require an
additional port on the same lane. The lane offsets forbid that. Two
south arrivals share a lane and two east departures share another,
different lane. Each doubled lane requires a black read there by the
class rank law. Both black reads and the three east-departing whites
arrive from below. Their five distinct predecessors together with a
downward through visit force six phases on the lower odd row.

Charge successive pairs from the top of the interior: pay nine for
two if possible, otherwise fourteen for three. If the third row would
overlap the lower boundary charge, its six visits and the nonempty
wall still give one extra. This proves the q term. The ledger gives
the parity correction and the exact diagonal frame handles all signs.
These are necessary bounds, not attainability or classification results.

## Replay

With Lean 4.36.0, run `bash path/to/check.sh .` from the repository
root, or `bash path/to/check.sh --direct` with the external import on
LEAN_PATH. The script checks source hashes, rebuilds the five modules
in a temporary directory, and audits the public theorem axioms.

