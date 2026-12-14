# Exploratory width-14 diagonal closure: C++ search and independent replay

**Not a Lean theorem.** The files here regenerate and check a candidate
finite witness for `LangtonsAnt.Fourteen.Control 43`. Neither a successful
search nor the independent C++ checker may be used as a proof of this
proposition. No inference about the unrestricted highway conjecture follows.

## Reproduction

On little-endian x86-64 Linux, use g++ with C++20 and approximately
650 MiB of free disk. From this packet run:

```sh
bash replay.sh /an/empty/output/directory
```

The programs generate files only in that directory. The 65 hashes in
`compact.sha256` commit to the exact compact witness (dictionary and 64
partitions). The two graph readers share the binary layout; the checker
does not call the search or read the DFS memo.

## Coordinate conventions

Write x = p.1-X and y = p.2-B+X. Relative height h=x+y is restricted to
0 through 14; relative level is x-y. Pair j contains levels 2j and 2j+1,
packed in a 15-bit word with height h at bit h. An east launch occurs at
x=y with even height e in 2,4,...,14. Its label is e for a regular launch
or e−1 for a direct return, distinguished by the post-read colour of the
immediately western cell. The two extra observations west of the cut
(x<y) are the twelve cells with y≤3 and the twelve with x≥4. From any
exterior state the observers allow every inward entrance across their
three external ports, irrespective of any other motion outside. They
are overapproximations, not independent physical witnesses.

The successful strategy stores at most five visible pairs and normally
retains four after projection. Its budget q=43 counts *pairs*, not
elapsed single steps. The guard checks the canonical future support at
east arrivals of height 2, 4 or 6. A wall is an impossible branch under
the diagonal band. Otherwise the first western return updates the board
and both observer sets. Dropping d pairs is allowed only when successor
rank plus d fits the previous rank. No depth failure or abstract cycle
is accepted as a terminal result.

## Witness and independent replay

1. `lamDump.cpp` performs bounded depth-first search with a weighted
   replacement cache. On success it writes 43,156,459 nonterminal
   action records. Each record encodes a suffix ID, first pair, shot,
   two exact observer set IDs, projection and budget. Deterministic
   wall/seed branches are rechecked and need no stored records.
2. `lamPareto.cpp` sorts each partition, removes duplicate records,
   then discards a rectangle of observer sets only when another
   rectangle at the same mask and shot contains it and has no larger
   budget. This leaves 23,098,075 rectangles at 15,409,696 distinct
   mask/shot pairs, on 5,605,483 visible masks.
3. `lamAudit.cpp` uses explicit (x,y) cell motion and cardinal turns
   instead of the search's paired update. It starts at the all-white
   exterior, independently reconstructs both triangle closures, and
   visits every retained rectangle. For each permitted next launch
   it checks a deterministic wall or seed within budget, or a retained
   containing rectangle within the residual budget. The expected
   52,255,680 successor checks comprise 41,111,105 nonterminal,
   10,980,541 wall, and 164,034 seed cases. Another 809,315 rectangles
   have no jointly viable next launch; this is not a claim that such
   a rectangle occurs on a real trajectory.

The numerical data are intentionally regenerated, not checked into
source control. `lamAudit`'s output is empirical evidence only. A
kernel-verified table checker and kernel proof of acceptance remain
separate proof obligations.
