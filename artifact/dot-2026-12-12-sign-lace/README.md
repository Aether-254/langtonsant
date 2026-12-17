# Cofinal complete crossings of old active returns

Import `SignTraceLace`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying compiled
absolute paths for `SignTraceAge` and its dependencies. The five modules
are rebuilt and the audit compared. Verify with
`sha256sum -c SHA256SUMS.txt`.

## The crossing theorem

Assume `Age.FrequentOld s P D`. For any minimum start T, common
overlap A, start separation H, right-end separation G, requested
lateness B and k>0, put M=(2k−1+H)D. There are n≥B and two groups of
exactly k pairs of query times each. Each pair (i,j) is a genuine
consecutive visit to one site: no query of that site strictly between
i and j. The read at i is white, the one at j black. All starts
are ≥T, and the two endpoint residues are Sink and Source respectively.

* All 2k starts are distinct. All 2k sites are distinct.
* The first group's right endpoints are in (n,n+M); the second
  group's in (n+M+G,n+2M+G). Within each group the pairs are listed
  in increasing order of the **right** endpoints only.
* For every left pair x and right pair y, **simultaneously**:
  x.start+H < y.start, y.start+A < n < x.end, x.end+G+1 < y.end.
  Thus every pair on one side crosses every pair on the other.
  No order on predecessor starts within either side is assumed,
  and extra crossings within a side are not excluded.
* Throughout the same A+1 consecutive snapshots n−A,…,n the 2k sites
  remain black and untouched. Each lies within the closed sup-norm
  square of radius M+floor(G/2) around the head at n. Each terminal
  query is a first black discovery relative to every reset within that
  block. These are cofinal blocks, not necessarily every late block.

See `build`, `Mesh.cross`, `Mesh.distinct`, `Mesh.protected`,
`Mesh.block` and `cofinal_grids`.

## Why the two sides separate

Every sufficiently late open window of mD steps contains m witnesses
already old enough at its left cut; apply the age law with extra age
mD. Take m=2k−1+H. Use age A+M+G at each left cut so the later group
is still old by A at the earlier cut. Among **all** eligible windows
starting after the chosen cutoff, take the least start-index threshold
c admitting k witnesses at or below c. The candidate set is nonempty
by the every-late-window result. Each attaining k-set includes c.

For a realizing window starting at n take the second window at n+M+G.
It contains at most k−1 starts ≤c: otherwise it too must contain c,
whose next visit is unique and cannot lie in two disjoint end windows.
At most H other starts lie in (c,c+H], because all starts are distinct.
This leaves k starts strictly above c+H. The argument needs no
monotonicity of predecessor starts with the ends.

## Scope

`interlace` supplies one D>0 for all these choices under finite active
supply at the source, Stable P with P>0, and infinite active supply in
every actual read limit. A finite initial board implies the source
supply hypothesis. The optional `conditional` takes the separately
verified supplied-limit implication explicitly for the nonstandard
Stable 104 case. No classifier is imported, no unconditional stable
period is asserted, and no nonstandard source is produced.
