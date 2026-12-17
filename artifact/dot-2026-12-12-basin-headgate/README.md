# Five occupied columns require at least 46 four-rank queries

Entry: `import BasinHeadgateReport`. Direct dependency:
`BasinTailraceReport`. Namespace `LangtonsAnt.Basin.Headgate`.
The nine modules are symbolic. No tables or simulator are used.

## Exact local hypothesis

Let q=false mean rank x+y and q=true mean rank x−y. Assume
`Buoy.Line s q x r 5`: the orbit starts strictly west of
column x−1, the half-plane from x−1 east is initially white,
and at rank r exactly the five columns x,…,x+4 of this run
are queried with both immediate neighbors x−1 and x+5 absent.
At rank r−1 every column x−2,…,x+5 is absent. These absence
conditions are for the entire orbit under consideration.
Other contacts outside these ranges are allowed. In particular
the proof uses neither translation periodicity nor a last visit.

`price` proves at least **46 distinct query times** in the
four-rank fence: columns x,…,x+5 at ranks r,…,r+2, together
with columns x+1,…,x+6 at rank r+3. No claim of attainment
or of 46 distinct sites is made.

## Argument

Label the lows A through E in increasing column order when
q=false and decreasing order when q=true. Match a low to
the peak one column east, two ranks higher. Seventeen peak
queries suffice immediately by the previous three-free-time
argument. Otherwise the five Dike inequalities must all be
tight. The signed internal junction values from west to east
are 0, −2, +2, 0. The peak payments in A-to-E order are
3, 3, 5, 3, 2; substituting a fourth visit at B or D would
already give a seventeenth peak query.

The exit junction at A is untouched before its return because
the preceding low is absent. At C the directed junction value
gives the corresponding chronology from the actual first white
read. Consequently each of A and C requires two approaches
from its own internal upper hub: one before the black entrance
to the low square, one before the earlier white peak query.

For B, three peak exits are already committed to the opposite
junction. None of the associated hub queries can immediately
follow a participating even time without forcing a fourth B
query. Hence both approaches to A are white, and an intervening
black read at that same hub is also free. For D two peak exits
are committed, so at least one of the two approaches to C is
free. The two hubs have different columns. This proves `fourth`:
four odd times independent of the immediate successors of all
participating low and peak times. Adding those to 21 even
queries and 21 successors gives 46.

## Replay

Use Lean 4.36.0 and an absolute LEAN_PATH supplying the
dependency and its prerequisites. Run `bash check.sh --direct`
for a fresh serial build and the axiom audit.
