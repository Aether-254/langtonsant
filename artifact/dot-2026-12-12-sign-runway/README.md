# A linear finite box for even-length parity observations

Import `SignTraceRunway`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying compiled
absolute paths for `SignTraceEcho` and all transitive inputs.
Verify with `sha256sum -c SHA256SUMS.txt`. All proofs are symbolic.

### Finite reconstruction by comparison

For two paths at arbitrary starts T,U, take a box of L consecutive
queries and a length cap n. Put k=floor((n−1)/4) with subtraction
clipped at zero. The sufficient minimum box in this proof is
`need n`: 0 if k=0; 15 if k=1; 8k+3 if k≥2.
**No optimality claim.** For L≥need n the following are equivalent:

* For every 1≤j≤k, agreement on the parity of the number of distinct
  sites on every length-4j+2 window wholly in the box.
* Exact distinct-site counts on every contained window of length ≤n.
* The same coincidence relation between all query pairs in the box
  whose separation is <n.

This uses all valid offsets, not just aligned starts. For instance,
a bit window at relative start a covers queries [a,a+4j+2), requiring
a+4j+2≤L. The pair at a,a+d requires a+d<L. See `recover`, `observe`,
`finite_iff` and `finite_bits`. In particular `full_box` determines the
whole partition of the first L queries using an enlarged observation
box of max(L,need L) queries and still only columns j≤floor((L−1)/4).
The theorem compares valid ant paths, not arbitrary bit tables.

### Why the ambiguity ends quickly

At lag d, a Double consists of Next bits at adjacent starts, where
Next means consecutive visits to one site. A pair of complementary
strings has opposite values every two starts within each string by
the distance-two exclusion. Hence one contains Doubles every four
starts beginning at offset 0 or 1.

* For d>4 the repeated arc diverges at its endpoint. Meeting again
  after three further moves forces the path back to the original
  axis. Neither site just reached can go backwards, by consecutiveness.
  Thus a run of Doubles at spacing four makes strict linear progress
  in one sign of x+y and cannot reach its lag-d copy.
* At d=4, three Doubles at spacing four are impossible separately:
  two flips force equal directions and the same turn, so the second
  successor repeats after eight with no intervening visit there, yet
  both incident arcs would repeat.

Consequently the two Next strings agree somewhere among offsets
0 through 4 max(2,floor(d/4))+2 inclusive (`nearby`). For each
critical length d+1 the matching bit supplies a seed. The observed
length-d+2 parities propagate it in both directions, including to
the boundaries. All shorter recovered lengths already cover the
**entire** box; their lookahead costs are not added together.
