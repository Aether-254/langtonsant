# First visits to fresh east and south cuts in a minimal diagonal strip

Assume a finite-support board and that all visits have B ≤ x+y ≤ B+10.
For each sufficiently distant east column X that is reached, the **first**
entry has height x+y-B in {6,8,10}. For each sufficiently distant south
row -Y that is reached, the first entry has height in {1,3,5}. Either
entry reads white twice and crosses back on its second step. If the two
records occur consecutively, east then south, they must be at heights 6
and 5 respectively. These are necessary conditions, not a claim that all
listed heights occur, or that later entries must obey the same restriction.
No assumption of periodicity, crossing order, or primitivity is made.

The one-sided lemmas work already for finite prefixes and need the floor
or the ceiling, respectively, the correct axis parity, and an initially
white triangle adjacent to the cut. Inside the triangle x<0 and 0≤h≤n+x,
where x is the signed distance to the record line and h the distance from
the wall. Only north-side launches are possible before first contact.
The proof allows arbitrarily long and adversarial motion outside.

- Corner and TightRecordPorts: small checked triangles of sizes 4 and 6
  exclude east height 2 and south heights 7 and 9.
- Nesting: a north exit may project the returning mask to a smaller
  triangle, provided the smaller continuation has itself been certified.
- NestedTables: 28, 318, 765 and 1332 masks at sizes 7, 8, 9 and 10
  exclude the next east height, 4. A direct size-10 search would require
  98,665 reachable masks. The Python generator is not in the trust base;
  the Lean kernel verifies mask closure and projection.
- TightFreshFront: the trajectory theorem is
  LangtonsAnt.WhiteBarrier.RecordCorner.tight_front_ports.

Use Lean 4.36.0 and the existing BP163TightStrip import chain; compile
Corner, TightRecordPorts, Nesting, NestedTable7, NestedTable8,
NestedTable9, NestedTables, then TightFreshFront
with lean -j1 -M1536 -DwarningAsError=true -o MODULE.olean MODULE.lean.
The optional make_nested.py regenerates all four NestedTable*.lean files next to itself.

Full rebuild with Lean 4.36.0: \`bash artifact/dot-2026-12-12-nested-ports/check.sh\`.
