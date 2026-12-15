# Seventeen units per seam for general diagonal drift

`LangtonsAnt.OddTransit.Atoll.period_width` in `AtollCertified` proves

    17 W ≤ 3 P + 24

for a consistent cyclic word of period P and drift (k,−k), with no
bound on |k|. W is the difference of extreme x+y levels. This improves
the 11/2 slope for W>6. `price` rounds P/2 upward to the required
parity. `physical_width` and `difference` apply to a finite-support
translating orbit, with either sign of either coordinate and equal
positive absolute displacement. These are necessary conditions, not
claims that equality is attained or that every word is standard.

## Proof

* Two adjacent odd levels each have a roster when they are interior
  and have at most seven visits. Each face records the number e of
  spare whites, number m of matched whites, and an alignment flag z.
  `congruence` tests adjacent alignments modulo the actual winding
  from a signed first-moment difference.
* `AtollWalk` through `AtollSound` give a finite lane test independent
  of the winding. In the normalized positive orientation, let X be
  the outgoing lower transit's lane. At each residue X+i, a letter
  records the two lower transits and lower spares at X+i, and the two
  upper transits and upper spares at X+i+1. The two matched whites
  have the lanes of their respective transits; flags indicate which
  matched whites actually face the seam. Consecutive letters determine
  the four middle port counts in lane X+i+1. A real word therefore
  yields a cycle that passes the one-cell compatibility and alignment
  tests. The cycle has exactly one copy of each transit token. A run
  of empty letters may be compressed to one empty letter. The recursive
  checker spends fuel only on nonempty letters; this is why arbitrary
  positive winding is covered.
* `AtollTariff` assigns prices by direction. For low rows the earlier
  26/5, 16/3 and 11/2 revenue bounds, congruence and Reef's exclusion
  of a crowded face opposite a low row leave only eight candidate
  deficits. Seven fail the sparse lane test. The eighth fails the
  ordered five-white path test using the previously proved Gulf
  square and return constraints. All reductions use Lean's kernel.
* A row with eight visits pays twelve per side: Reef rules out an
  adjacent face charging less than five. Larger rows pay fourteen up,
  thirteen down. Each wall and its adjacent interior odd row retain
  eleven units net of the inward tariff. Thus the face ledger pays
  seventeen per seam with three units per visit. `splice` reuses the
  same ledger between separately established lower and upper cut
  bounds, losing at most ten units at the interface.

Run `bash check.sh /path/to/repo`, or `bash check.sh --direct` with
the prerequisites on LEAN_PATH. The script hashes the packet, replays
the modules in order in a new output directory, and checks the public
axiom audit.
