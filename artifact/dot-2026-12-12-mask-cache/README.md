# Cached local chart verification with sparse transcript geometry

Entry point `import CacheBill`, namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Cache`.
Replay with `bash check.sh PATH` providing **both WeaveStamp and
ChartSolver** and their dependencies. All verification is symbolic;
no concrete graph is constructed.

For every literal mask l and proposed chart t, with no premise on either,

    fallback l t : test l t = Chart.verify (shrink l) t.

Thus a true result refutes occurrence, and a suitable chart exists exactly
for absent masks. A false result on one arbitrary chart remains
inconclusive. The implementation that recomputes historical records in
ChartSolver is unchanged.

## Two passes

1. Reject a wrong chart size immediately. For m=shrink l and C=card m,
   cache the C outgoing edges, including undefined ones. `rows` validates
   the entire array of bounded distance and endpoint labels against
   this graph before using any label to request transcript geometry.
   At a sink require (0,z). Only zero-rank rows with a successor are
   breaks; a positive-rank edge must have the same endpoint and drop by
   exactly one. At a break z→y the endpoint of **both** rows is z.
2. Only after that validation, each break follows k=r(y)+1 cached edges.
   `checked_break` and `safe` ensure 0<k≤C and that this really is the
   first return, not just a number supplied by the prover. The ordered
   source indices feed `Weave.emit`. One positive stamp invalidates
   the refutation. A zero cost, including every undefined edge,
   requests no stamp.

`external l a t` optionally accepts a proposed edge array a.
`external_eq` proves it equals the conjunction of the exact cache check
and `test l t`, including malformed inputs. `linked_iff` checks size
and pointwise equality on all natural numbers under the specified
out-of-range default. The internal sweep helper alone is not a test
for an arbitrary, untrusted successor function.

## Accounting

For any chart passing the first pass, let S be the sum of first returns,
B the number of breaks and D the total number of selected transcripts
for a complete second pass. With d=floor(M/L), `aggregate` proves

    D ≤ S ≤ C,    S ≤ dD ≤ S+(d−1)B,    9D ≤ S+8B.

If there are no breaks, all these quantities except C and d are zero;
d≥9 is used only when there is a genuine circuit. These bounds count
indices and decoded transcript samples, not CPU time, memory use or
the physical cost of computing the original edge array.
