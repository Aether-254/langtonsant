# The saturated corner: nine visits to the facing odd row

`LangtonsAnt.OddTransit.Reef.nine` in `ReefCorner` is a period-free
necessary condition for a consistent cyclic word with displacement
(k,−k), k ≥ 2. Let q be a `Ray.Roster` on odd level t, and let s be
either side. Suppose the two matched whites both face s, there are no
other whites facing s, and the two black transits are not aligned
(`q.align = false`). Then the level t+2 (s=true) or t−2 (s=false)
has **at least nine visits** in the period. No assumption that the
facing level is itself interior is needed. There is no claim of
attainment or of a lower bound of nine on a *single cut*.

## Proof outline

1. Write X,Y for the lanes of the outgoing and opposite black transits,
   respectively. Let U,V be their shifts by +1 or −1 according to s.
   In the middle even row the near entry multiplicities are 2 at X
   and 1 at Y; the near exit multiplicities are 1 at U and 2 at V.
   Nonalignment means X differs from V. `ReefFace` through `ReefEight`
   combine the one-lane inequalities with totals on disjoint lanes.
   Coincident X,Y force nine visits. When Y=U the three consecutive
   lanes force nine as well, except that winding three is handled using
   the earlier Gulf exclusion of eight.
2. Assuming at most eight visits, `thin` (module `ReefSeven`)
   and `outlet` force the following pattern. The middle row at X has
   three visits, all leaving for the facing row at U. That cell has
   exactly those three arrivals. The two returns from it enter the
   middle row at U, where there are at most three visits in total.
3. `Reef.transport` is a separate general lemma, not limited to small
   cells. If every visit of one class is sent to a class of no greater
   size with a fixed score increment, then the map preserves stable
   ranks and hence colors. Indeed the resulting map on the finite
   initial interval of ranks is strictly increasing, so it is the
   identity. The score is k·phase − P·x, accounting for period wraps.
4. At least one of the two returns to the middle U is white, since at
   most one stable rank below three is odd. Trace it back: its previous
   visit on the facing row is a white bounce; the saturated edge forces
   the previous visit at the middle X to be white too. These four steps
   take the word from the original X back to X, increasing the score by
   4k. But the only possible arrival there is the matched white, no later
   in score than either possible departure. This is a contradiction.

Run `bash check.sh /path/to/repo`, or `bash check.sh --direct` with
the prerequisites already on LEAN_PATH. The check builds all modules
in order in a fresh output directory and audits every public theorem.
