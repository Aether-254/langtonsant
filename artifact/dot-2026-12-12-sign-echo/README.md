# Even-length parity observations determine a whole suffix

Import `SignTraceEcho`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo`. Run
`bash check.sh "$LEAN_PATH"` with Lean 4.36.0 and absolute compiled
paths for `SignTraceSlice`, `SignEdgePair` (from `SignTraceEdge`),
and their transitive inputs. Verify with `sha256sum -c SHA256SUMS.txt`.

### New obstruction at distance two

For any two visits i<j to the same site, let Next(i,j) mean there
is no visit to that site strictly between them. The analogous
property for traversals of a directed edge is Again.

* `no_adjacent`: Again(i,j) and Again(i+1,j+1) cannot coexist.
  At the middle site, take the first return after i+1. Exactly one
  of its incoming or outgoing arcs repeats. Before j+1 this violates
  consecutiveness for that arc; at j+1 both would repeat.
* `no_two`: Next(i,j) and Next(i+2,j+2) cannot coexist. The two
  endpoints and the incoming axis at the start force the same
  two-step midpoint. The two arcs would then violate the first rule.
* `somewhere`: for any two paths, any starts T,U and any fixed
  lag d, at some relative offset the two Next bits agree. A constant
  complement would propagate each positive bit by four. A positive
  lag with a return must be divisible by four; this would trap one
  orbit. No finite support is required.

### The suffix criterion

`reel s a k` is the parity of the number of distinct sites queried
in [a,a+4k+2). Only positive k are observed, i.e. lengths 6,10,14,….

`array`: reset strip agreement through horizon n, at all offsets
on the two suffixes, is equivalent to agreement of these bits at
all offsets for 4k+1≤n. Thus the last sample may use **n+1** queries.
The argument uses the entire suffix, not only a finite observation
box. At each missing length 4k+1 the next length's parity propagates
size equality in both directions along the offsets. One offset with
equal Next bits supplies the initial equality.

`reel_iff` gives the whole reset metric. `scan_iff` characterizes
fixed-horizon stability with a separate cutoff per column; `period`
uses one common cutoff to characterize a physical P-translation
under finite active supply. The 104 adapter `standard` retains the
separately verified finite-limit bridge and uses the **odd-length**
film for its extra growth test, not the even-length reel decoder.
