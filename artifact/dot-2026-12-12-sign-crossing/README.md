# Two distant active sites over arbitrarily long blocks

Import `SignCrossFrequent`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying absolute
compiled paths for `SignTraceTicket`, `BandEscape` and their dependencies.
Four local modules are rebuilt in a fresh directory and their axiom
audit compared. Verify with `sha256sum -c SHA256SUMS.txt`.
Published BandEscape.lean source SHA256:
`edd19d01b45ea939eb38d2ded08a103290f5a7c5bc50882b81e9f428af58061a`.

Assume finite active supply: only finitely many initially black sites
are ever queried. In particular finite support suffices. No stability of
the moving Hamming metric and no pointwise transience are assumed.

## One exception at bounded gaps

A site is remote at cut n if it is currently black, is queried at or
after n, and lies outside the **closed** radius-R square about the
current head. Under Supply, some positive translating period exists iff
there are R,L,T such that every block of L+1 cuts starting at n≥T has
**some cut with at most one remote site** (`Frequent`, `test`). The
exceptional site may change from cut to cut.

In the absence of a translating tail, for every T,R,L there is n≥T
and **one fixed pair of distinct sites** simultaneously remote at
all cuts n,n+1,…,n+L (`Thick`, `obstruction`). The pair and the
start may depend on all three parameters. This is a cofinal block
claim, not a claim of two remote sites at every sufficiently late cut.
It does not require or assert large distance between the two sites.

## Why the entire block fits

Consider consecutive records (i,j),(k,l) in order of departure. Each
record itself joins consecutive visits to its site. Given any M, each
sufficiently late record has such a successor with i<k and k+M<j<l
(`successor`, `overlap`), since the first-use horizon diverges and
the absolute endpoint just after i is j+1. This forces distinct sites.
During k<n≤j both sites are black and have future queries.

For a block of L+1 cuts at radius R, let H be the published BandEscape
duration bound on a list of 2(2(R+L)+1)² sites. Choose M=H+L. Search
only at k+1,…,k+1+H, against both closed squares of radius R+L.
They cannot cover that whole search window, even if the two lists
overlap. The first chosen outside cut n leaves room for all L further
steps before or at j. The speed bound keeps both sites outside radius R
throughout the block (`escape_two`, `reserve`, `fit`). In fact
k+2R<n and n+L+2R<j (`Block.margins`). Thus each sufficiently late
record gives such a block with its successor (`late`).
