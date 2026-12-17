# A straight rail with a reflected reverse spiral

Import `SnowTurnArm`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.TurnArm`. Choose natural
b,m,k with b>0 and k²≤m. `splice` gives a finite initial state
with exactly B=b+m distinct marks, all of them queried over
[0,N), and exact counts

    N = 8b + 2m + 2k + 6,    V = 6b + 2m + 2k + 5.

Here V counts distinct queried sites, so 3V−2N−2B = 2k+3.

After two forced returns at the gate, all previous queries
in the current frame lie in y−x ≤ 1. Every old initial mark
also lies there. The seam query is white at (−1,1) and sends
the ant north; the reversed arm uses only y−x > 2.

The explicit list of arm reads reverses the original bits.
Reflection cancels the change of handedness from reversal;
the `geometry` lemma gives pairwise distinct query positions
for those reads. `disjoint` excludes both old queries and
initial ink. `joined` realizes those reads by the physical
paint-and-stroke theorem. It counts the seam once and keeps
the two forced returns separate from the new discoveries.

Run `bash check.sh` for a strict replay and axiom audit.
