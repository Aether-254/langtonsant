# Primitive Hamming clock and the three onset times

Import `SignTraceOnset`, namespace `LangtonsAnt.SignTrace.Onset`.
Use Lean 4.36.0 and run `bash check.sh "$LEAN_PATH"` with absolute
compiled paths for `SignTraceHighway`, `CanonicalClock` and their
prerequisites. The latter source is from
`dot-2026-12-12-canonical-clock`, SHA256
`1d8c724ec53e76b86ebfb48aa8084799b9288d7be350d90f575b9633fc2e91af`.
All four local modules rebuild in a fresh directory and the audit
is compared. Verify with `sha256sum -c SHA256SUMS.txt`.

## Exact clocks

Assume a finite initial board with **some positive translating
suffix**. Equivalently, one may start with a positive affine step
of its time-zero Hamming distance H. Then `classification` and
`of_affine` supply unique clock data (`determined`):

* u is the earliest physical translation start (pose and reads).
* a is the earliest start of a constant affine Hamming step,
  i.e. H(i+P)−H(i)=d for all i≥a, with some P>0 and integer d.
* L is zero if there is no query at any **initially black site**;
  otherwise L is one plus the index of the last such query.
  The color read on that query need not be black.
* p>0 is the **same primitive period** for physical shifts and
  affine Hamming steps. The drift at u with lag p is also unique.

For each proposed **positive** lag Q and start T, some physical
shift holds iff u≤T and p divides Q. Some affine Hamming step
holds iff a≤T and p divides Q. For specified d it must also equal
H(T+Q)−H(T) (`criterion`). Lag zero is tautological with zero
step. At a, the primitive p-step is attained with net growth ≥8.
These are conditional statements, not universal periodicity claims.

## Exactly two latest clocks, except at zero

`shape` gives the complete alternatives:

    u=a=L=0,    u=a>L,    u=L>a,    or    a=L>u.

In particular, with no initial-black contact, a=u. If u≠L then
a=max(u,L); at a positive tie u=L, the Hamming onset is **earlier**.

The proof works for any two eventually equal binary streams with
the same primitive period. Their periodicity starts bound each
other via their first permanent agreement L. Conversely the streams
must agree from max(u,a), since one can advance by enough common
periods to reach permanent agreement. A positive triple tie at
i+1 is impossible: both streams must fail their period comparison at
i or their respective onsets could be moved left. Their values at
i+p already agree. Two Boolean values each unequal to that common
value must agree with one another at i, contradicting the last
mismatch. See `defect`, `mismatch`, `no_triple`, `trichotomy`.

More generally `exists_clocks` and `shape` require only a physical
translation and a **finite-support observation reference** R,
independent of the physical board. Then a is the disagreement-stream
onset and L concerns R-black sites. The scalar Hamming statements
above specialize to the time-zero board. No assertion that every
alternative is attained by time-zero references is needed.
