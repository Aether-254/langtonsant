# Consecutive directed-edge criterion and interlacing

Import `SignTraceEdge`. Namespace `LangtonsAnt.SignTrace.Grid.Local.Edge`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying absolute
compiled paths to `SignTraceLabels` and all transitive inputs. Verify
`sha256sum -c SHA256SUMS.txt`. No new numerical certificates.

* `arc s i` is the directed move from query i to query i+1. `Again s i j`
  says i<j, equal arcs, no intermediate traversal of that arc. For two
  consecutive visits i<j to one site with **i>0**, exactly one incident
  arc repeats, with no intervening traversal: incoming at i−1,j−1 iff
  the headings agree, outgoing at i,j iff they differ. This uses the
  equal axis at a fixed site and the color flip on a consecutive visit.
* `Closed.holds`, `Holds.interior`, `finite`: matched sites in [T,U]
  imply matches of consecutive arc pairs in [T,U), which imply matches
  of **all** site pairs with T<i≤j<U. Each test uses the same strict lag
  cap j−i<n. Targets need not preserve consecutiveness.
* `by_gap` and `stable_iff`: on any board, for each fixed lag d a
  separate eventual implication from consecutive equal arcs i,i+d
  to equal arcs at i+P,i+d+P is equivalent to fixed-horizon reset
  stability. Along each phase an eventually persistent Boolean settles.
* `geometry`, `translation`: one cutoff for **all** lags is equivalent
  to eventual whole reset-metric agreement. Under finite active supply
  it is equivalent to a physical period P; the forward site shift starts
  at cutoff+1, and the highway onset may be later. `escaping` gives
  cofinally late failures at arbitrarily large lags if P>0, fixed-horizon
  stability holds, supply is finite and that translation fails.
* `supplied`: if P>0, supply is finite, the source is stable, and all
  read limits have infinite active supply, there is one D>0 for which
  every k>0 and T,A,H,G,B admit two k-element lists at a cut n≥B.
  Each (i,j) has T≤i, i+A<n<j<n+2((4k−2+H)D)+G+1 and is a consecutive
  directed-arc return. Its last snapshot j+1 can attain that upper
  endpoint. Every left pair (i,j) and right pair (u,v) obey i+H<u and
  j+G<v, hence i<u<n<j<v. Ends are strictly ordered across the joined
  lists. All 2k arcs are distinct (`Net.distinct`), so starts are
  distinct too, with no within-side start sorting assumed. We select
  one offset per side before shifting and allow the sides to differ.
  `nonstandard` at P=104 takes the finite-limit-to-standard bridge as
  an explicit premise. No unconditional nonstandard example is asserted.
