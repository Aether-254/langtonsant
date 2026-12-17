# A common finite envelope of all affine active-hit bounds

A site is active if black now and queried now or later. A true
hit is a snapshot with at most k such sites; a visible hit looks
only D positions ahead from that time, including the current query.
A sample is any list of distinct hits in a half-open interval.

Assume `Best k q Q` with **q>0**. In
`LangtonsAnt.Bilateral.Active.Envelope`, `simultaneous` gives
B>0, M, and a fixed list of exactly 2B rows. Their lengths are
0,1,…,2B−1, in order. Each row of length n has one normalized
finite source (north at the origin, ≤6B initial black marks,
all active) and a sample of x true hits in [0,n).

* **Exact short maxima.** That same row attains the maximum x
  over all boards, starting times and samples at length n, both
  for true hits and for visible hits at **every** D≥M. The
  compared initial boards may have infinite support. Choose a
  maximum at M by minimizing n−x, then represent the sample by
  true hits in a single crop and normalize (`maximum`,
  `Table.attained`).
* **All slopes.** For natural z,P,C, the bound P·hits≤z·length+C
  holds in every interval of every source iff qP≤zQ and each
  listed pair (n,x) satisfies P·x≤z·n+C. The criterion is
  identical for true hits and for visible hits at any D≥M.
  For P>0 the slope condition means z/P≥q/Q.
* **Sharpness.** At every allowed slope the least intercept is
  attained on a listed row, with equality, including intercept
  zero via length zero. The maximizing row may depend on the
  slope, but the list, its realizing sources and M do not.

These are existence statements, not numerical cutoffs. Equality
of all affine envelopes does not assert equality of true and
visible hit sets on any particular original board.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveReceipt` and its dependencies. Both modules are rebuilt
and all 19 theorem axiom reports compared exactly.
