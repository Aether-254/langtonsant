# Two-lane directional pressure, independent of period

For a consistent cyclic word with drift (2,−2), write V(t) for the
number of phases on layer x+y=t and B for the number of moves from t
in the selected direction s (s=true means toward larger x+y). The
number of arrivals on the selected face is also B. There is no upper
bound on the period or span in these statements.

* `Pressure.odd_row`: for odd t, V(t) is not 3 mod 4 and B is at most
  three times the opposite count plus two.
* `Pressure.even_row`: for even t, V(t) is not 1 mod 4 and B is at most
  three times the opposite count.
* A face at t is **concentrated** when all phases touching that side
  belong to the same translation class (same parity of x).
  No hypothesis is made on phases touching only the other side.
* `Pressure.odd_pressure`: for a concentrated face on an odd row,
  the next outward cut has between 3B−2 and 3B crossings in each
  direction. Two rows away, V is at least 4B−3, improved to 4B−2
  whenever B is divisible by three.
* `Pressure.even_pressure`: on an even row the corresponding bounds
  are [3B,3B+2] and V ≥ 4B. Equality in the latter forces 3 to divide B.
* `Pressure.four_pair_mass`: two adjacent strictly interior odd rows
  at t and t+2 with V=4 each force **both** V(t−2) and V(t+4) to be
  at least 10. The two cuts just beyond the pair, from t−1 to t−2
  and t+3 to t+4, each have at least seven crossings in each direction.
  `Pressure.four_pair` also records the common lane and exact local
  3:1 outward/inward split for each of the two minimal rows.

All names above are under `LangtonsAnt.RankPorts`; the entry module
is `PressurePair`. These are necessary conditions, not existence or
sufficiency claims.

## Method and replay

Retimestamp each lane by four times the local stable rank. This
preserves its alternation and cardinalities, not physical travel times.
No matching across different rows uses the synthetic timestamps.
Ordinary cut conservation transports only port counts. A concentrated
face sends all-in and all-out traffic to separate lanes on the next
row. This saturates the through count, and the next paired face forces
a small residue-dependent surcharge. For a minimal pair the existing
two-strand seam theorem prevents a matched white from facing inward
and gives a lane offset. Since there are exactly two lanes, the offset
identifies the unique occupied lane at each minimal row.

Run `LEAN_PATH="$prior_olean_paths" bash check.sh --direct` from this directory
with Lean 4.36.0 and the preceding compiled modules on the absolute,
colon-separated import path. The script verifies the
manifest, compiles the listed modules with the pinned Lean toolchain
and audits all public theorems. The direct imports are TwinFace,
RankedPeek, SparkBalance and TwinGeometry. There is no new search or
trusted numerical input.
