# Global occurrence of an exact finite record mask

Entry point `import MaskPhase`. Namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks`.
Run `bash check.sh PATH` with **BeamReader**, **RecordCode** and their
transitive dependencies on the supplied Lean path. No mask instances are
enumerated during proof checking.

## Statement and scope

For a Boolean list l of positive length q, `Occurs l` means there is
**some** initial view with a finite rectangle containing its ink, and
some departure time T, such that for every i≥0 the historical-growth bit
at T+i equals l[i mod q]. The historical rectangle includes the initial
head and all visited sites in addition to the fixed bounds. The binary
clock need not be primitive; there is no constraint on earlier bits.

* `verdict_iff`: `verdict l = true ↔ Occurs l`. This is a total decision
  for each specified list, **not** a test of whether a given input board
  will ever reach the mask. The empty list is outside the definition.
  Every all-zero list is rejected before searching: a positive-length
  clock must contain a mark, by escape from any bounded historical box
  (`Occurs.mark`, `no_mark`).
* Put D=floor((q−1)/2), M=2qD and N=2^M. There are N candidate indices
  0≤r<N, not necessarily distinct boards. Each `start q r` is a finite
  black list of length at most M with pose (0,0), east. Its view uses the
  smallest rectangle containing those points and the origin.
* For **any** marked offset d<q, `occurs_iff_seeded` gives a stronger
  witness: one such seed translates physically and repeats its reads
  from state time zero with period 2qk, 1≤k≤N and eastern displacement
  at least k. Its required ordered mask begins at the exact tested
  departure `stamp q d = 2qN+(q−d−1)`. This is a guaranteed alignment,
  not a least-onset assertion.
* `pick` uses the first marked d and a bounded search over indices.
  `picked` certifies the returned finite seed, ink bound and requested
  mask at the stamp. The probe checks the initial q bits there and the
  fixed-start cycle detector. It does **not** require physical translation
  from zero of every accepted candidate. The immediate translating witness
  above is an existence result, separate from that executable selection.

## Why the reduction is complete

1. Sample the marked phase d at intervals 2q. After q startup samples,
   a quarter-turn if necessary makes every sampled launch eastern. A
   collision supplies the actual physical translating block. Its initial
   state time is U=T+d+2q(q+i)+1 with i+k≤N. All its future sampled posts
   remain fresh and advance. The source may be arbitrarily old.
2. At U the eastern half-plane including the post is blank. After M moves
   the source never queries west of the post again. For the first M reads
   reconstruct the initial colors on just the queried sites from the
   transcript, using the **first** occurrence at any revisited point.
   The resulting normalized seed retains a subset of the old black cells.
   All other future queries have initially white color. Agreement on the
   full future query set forces identical translated poses, reads and
   toggles. This does not require agreement on the whole tape.
3. The new tight initial enclosure sits inside the old historical box at
   U after translation. Therefore every original mark survives
   (`Copy.positive`), but extra early marks are possible. For each offset
   n≥P=2qk, the old P-block at U+n has exactly the drift mass by its
   assumed clock. The copy's P-block at n has **at most** this mass by
   physical translation from zero. Inclusion of the two hit lists is
   thus equality, proving pointwise equality of bits for all n≥P
   (`Copy.exact`). This step does not assert equality before P.
4. The stamp is ≥P, and U+stamp−T=q(2(q+i+N)+1). Thus the original
   ordered phase, not just its cyclic class, is recovered. All four
   physical orientations are handled by `canonical`. Independently,
   `reroot l k` moves the first bit to phase k; `phase_iff` and
   `verdict_phase` prove global cyclic invariance using the same physical
   trajectory with a changed start.

These bounds provide a finite symbolic reduction. The reference search
is intentionally simple; no practical runtime is claimed.
