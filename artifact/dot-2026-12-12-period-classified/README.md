# Every finite-support 104-step translating tail is standard

`Period104Verified` closes the classification: for every finite initial
board, a translating 104-step tail is the standard highway. Equivalently
the read sequence is eventually 104-periodic exactly when the trajectory
is eventually standard. Every consistent 104-step word is a cyclic phase
of that standard word.

The proof combines the checked axial exclusion, the bounded-span
classification, and the ranked-port search below. It also proves the
universal period-104 existence conjecture equivalent to the universal
standard-highway conjecture; it does **not** prove either universal
existence claim.

## Width bound for period 104 with diagonal drift

The theorem `LangtonsAnt.RankPorts.layerWidth_le_thirteen` accepts only
a consistent word of period 104 and drift (2,−2). It bounds the cyclic
span of the layers x+y by 13 (thus by 12, since the span is even).
No standard word, matching finite prefix, growth rate, box, or
minimality is assumed. This is a classification ingredient, not a
proof of eventual capture.

## Derivation

1. Rank visits to (x+y, x mod 2) by stable time i−104 floor(x/2).
   Every class alternates reads, and its times differ by at least four:
   the heading-corrected horizontal coordinate 2x−horizontal(d) advances
   by one modulo four. The existing FIFO lemma of TwoCellDiagonalRank
   pairs rank-sorted port lists under the cyclic successor. It remains
   to apply the constant lift shift to each port's clock.
2. Start from either extremal layer and expose complete layers inwards.
   There are two lanes. A visit's bit records arrival from the exposed
   side, and its outgoing bit is the XOR of this bit, the rank parity
   and the depth parity. An interface has four lists (arrivals and
   departures in both lanes). The two total crossing counts are equal
   and positive at every internal interface. Their common value is
   charged to the parity of the cut. From the top the even/odd charges
   are 27/25, from the bottom 25/27, by the four direction counts.
3. At a new lane, merge the incoming and outgoing lists in rank
   order. Include visits touching neither known port. A slot carries
   bounds on clock differences, so the checker can reject unequal
   times at one visit, or insufficient time between visits. The
   remaining proposals identify old slots with their chosen visits,
   impose rank gaps and apply max-plus Floyd–Warshall. A positive
   diagonal is impossible. Project the surviving matrix to the far
   ports with the exact edge offsets. Only sound over-approximations
   are needed; the exploration need not preserve every constraint.
4. `RankedPacked` proves the parallel digit implementation. An entry
   is a lower bound on the column time minus the row time, biased by
   16,384. Each possible actual time lies in [−6000,6000], so an
   unknown entry can start at zero, and an entry justified on a
   real path is always below 32,768. A 17-bit digit allows a guard
   bit for comparison. All arithmetic is on unbounded naturals.
5. If the span were at least 14, the first seven cuts from opposite
   ends are disjoint. Either the top seven cost at most 25 or the
   bottom seven cost at most 26. For each possibility reserve at
   least one crossing for each remaining required cut. When the
   suffix costs at most 21, its opposite prefix must be in a verified
   table of cheap signatures. At their common layer check the two
   lane counts and the number of through-visits. Neither main scan
   reaches a 14th crossing.

## Reproduction

Lean 4.36.0. The only upstream import is `TwoCellDiagonalRank`. With
that module built, compile the sources in the order in `check.sh`.
The four leaf-check files take most of the time. Their numeric split
points specify only a division of conjunctions; the kernel reduces
all leaves directly. No external solver, native_decide, or unproved
atlas completeness assumption is involved. Run `AuditRanked.lean`
for the exported theorem audit. For the complete public adapter, supply
precompiled `CertifiedWidthTwelve` and `Axial104` plus their transitive
imports: `bash check.sh <LEAN_PATH>`.  The driver rebuilds all rank
modules and both public adapter modules in an isolated directory.

From a directory containing these sources and compiled dependencies,
`python3 regenerate_ranked.py` regenerates and compares the five
generated sources without modifying them. Use `--direct` if invoking
lean directly with LEAN_PATH rather than through Lake. To write fresh
copies specify `--output DIR`. The generator is optional and untrusted;
it replays the Lean transition functions to suggest the small table
and to split work between independent kernel reductions.

The reproducible traversal visits 4,410 prefixes. The cheap top and
bottom scans check 981 and 1,131 matrices and supply 534 distinct
signatures. The main scans check another 1,719 and 2,465 matrices.
