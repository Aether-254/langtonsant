# Executable reduced signature for translating finite ants

Import `SignTraceSignature`, namespace `LangtonsAnt.SignTrace.Signature`.
Use Lean 4.36.0. Run `bash check.sh "$LEAN_PATH"` with absolute compiled
paths for `SignTraceOnset`, `SignCheckBlank` and their transitive
dependencies. The checker recompiles all nine local modules in a fresh
folder and compares the axiom audit. Verify files with
`sha256sum -c SHA256SUMS.txt`.

## What the executable computes

Given a finite state f and **a proposed positive translation witness**
(U,P,w), `extract f U P w` returns `some r` exactly when P>0, the proposed
pose translation holds forever from U, and r is the unique certified
profile of f (`extract_iff`, `unique`). An invalid witness yields `none`;
that says nothing about other periods or later starts. No assumption of
universal highway convergence is made. The internal worker `build` may
also be used when the witness has already been proved valid (`certified`).

The returned fields are:

* u: first physical translation start, for position **and** direction.
* a: first affine start for H, the number of sites where the current
  board differs from its time-zero coloring.
* L: zero when no initially black site is ever queried; otherwise one
  past the last such query (`absent_iff`, `last_iff`). The site's current
  color is irrelevant.
* p: common least positive period; v: associated drift; d: associated
  **signed** Hamming step, with 8 ≤ d ≤ p. It is not the number of
  sites discovered.

All other witnesses are answered arithmetically (`answers`). For any
positive lag Q and start T:

    shiftAt r T Q = some z   iff T≥u, Q=p*k, k>0, z=k*v.
    stepAt  r T Q = some D   iff T≥a, Q=p*k, k>0, D=k*d.

These are exact conditions for the physical translation and for
H(i+Q)−H(i)=D for every i≥T, respectively. At Q=0 the outputs are always
the zero vector and zero step. `translation` and `affine` give the laws
directly; arithmetic queries need no simulation. Tiny arithmetic examples
in the audit are not claims of profile realizability.

## Why the finite bounds suffice

1. `parameters` gives u≤U, p∣P and p≤P. A positive divisor q is checked
   by comparing P read pairs at lag q from U. Prior P-periodicity makes
   this exact on the infinite suffix (`periodic_check`). The earliest
   accepted lag is p (`period_eq`).
2. A streaming comparison at lag P on indices 0≤i<U finds u. Its result
   is the largest i+1 at a mismatch, or zero. The primitive clock ensures
   the supplied positive multiple P has exactly the same first start.
3. For L, `early` includes every query before U. For each phase
   U≤i<U+P and initial black site q, `mark` tests the unique possible
   k≥0 with q=pos(i)+k*w. It divides by one nonzero signed component
   and checks **both** coordinates. A hit contributes i+P*k+1. Nonzero
   drift is guaranteed by the positive witness. `late_le` proves these
   finitely many checks cover all indices from U onward; `before` handles
   a prefix-only last hit. Quotients, not simulations, handle arbitrarily
   remote contacts. Duplicate initial black entries are harmless.
4. If L≠u, a=max(u,L). At L=u=0 all three starts are zero. At a positive
   tie L=u the last raw and contact mismatches cancel: a<u. Only then
   does `affineStart` run a second comparison, of disagreement bits
   before u (`starts`).
5. `rise` sums raw turn signs (+1 white, −1 black) for p steps from U,
   not necessarily the observed Hamming increments there. A cyclic shift
   to a block after both L and a proves this is the exact signed Hamming
   step (`unshift`, `attained`). There is no need to run the ant to L.

The translation verifier is the published `Oblique.Footprint.check`
imported through `SignCheckBlank`. All claimed implications, including
arithmetic decoding, are checked in Lean, not based on interpreter output.
