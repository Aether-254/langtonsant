# One exact clock for four trajectory observations

Import `CanonicalClock`; namespace `LangtonsAnt.Oblique.Clock`.
The results hold on **any initial board**, with no finite-support
hypothesis. No existence assertion for the general highway conjecture
is made.

## The equivalences

- `reads_iff` and `heads_iff`: a lag P is an exact read period from t
  iff it is a heading period there iff some physical translation with
  this lag already holds there. There is no factor of four in the
  conclusion. Equal reads allow an apparent rotation of the two
  poses; iterating a nonidentity rotation four times would give a
  positive zero-drift period, contrary to escape.
- `spatial_iff`: translated positions from t with lag P and drift v
  are equivalent to the full physical translation **from t+1** with
  the same lag and drift. Consecutive positions give the next heading.
  Conversely, the next pose determines the preceding position.
- `pull`: whenever a positive shift holds, every eventual shift is
  valid from that same start. This uses cancellation of equal remote
  translations and needs neither a common phase nor a common period.

## Primitive signature and synchronization

`fundamental_of` and `Fundamental.eq` prove existence and uniqueness
of a reduced signature (u,p,v) conditional on any positive physical
period. The least start u and least positive period p are attained
simultaneously. The following observations now have exact criteria:

- A **positive** physical lag Q at T occurs iff T ≥ u and Q = p k for
  some positive k. Its drift must be k v. The heading and read periods
  have exactly the same range.
- The **position-only** criterion is identical except that the lower
  bound on T becomes max(0,u−1).
- Every zero lag is allowed, with zero drift.
- Two distinct suffixes have identical infinite read words iff both
  start at or after u and the starts are congruent modulo p. With
  ordered offsets a ≤ b, `synced_shift` specifies their displacement
  exactly, even without a prior signature.

These are statements about infinite observations and the primitive
signature, not a time bound for discovering one from arbitrary input.
The fixed canonical phase of a named word can start later than u.

Run `bash check.sh` using Lean 4.36.0 from this checkout. The script
checks the source manifest, rebuilds the local imports and compares
all 15 kernel axiom reports. No generated numerical oracle is used.
