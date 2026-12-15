# Dyadic finite-state decision with two stopping conditions

Import `ChordStride`. Namespace: `LangtonsAnt.Oblique.Chord.Stride`.

For any finite board `f` and integer D ≥ 0, `diagnose f D` returns either:

- `.broken i j`: the positions at i and j share x or y, and differ by
  strictly more than D along the other coordinate. This **pair** alone
  rules out every signed, nonaxial strip of normalized width ≤ D from
  the start. It does not rule out an eventual translation.
- `.locked t P v`: a verified positive-period physical translation.
  Its direction can be axial. This is not by itself an acceptance:
  the exact profile from this witness still has to be tested.

In both branches, `diagnosed` proves the observation valid.
`diagnosed_at` locates the first successful dyadic stage. The
choice in the termination proof is erased from the executable;
there is no unbounded search left as an extra hypothesis.

## Why it stops

At stage n let k = 2^n. Record the first k positions and one
representative observation for each distinct row and column. Compare
each position to these representatives. On a miss, all axis chords in
the sample have length at most 2D, rather than D. That factor two is
harmless: misses at every stage would give a global bound and hence
an eventual translation by `effective_tail`.

Next use the state after k moves as an anchor. Test each positive
period up to k there. A 32-heading echo is only a filter; a pass
requires a full finite, sound and complete comparison along all
future translated rays. Therefore, if a translation exists, a
sufficiently large anchor succeeds unless an earlier chord already
ended the search. `completes` combines the two arguments.

## Public decision procedure

For natural α, β with β > 0, `decideStrip f T α β` first advances by
T. It calls the diagnostic at D = floor(α/β); the negative certificate
has an integer separation, so discarding the fractional part is
sound here. In the other branch `profile` checks the exact price.
`decideStrip_iff` identifies acceptance with `Strip f.toState T α β`,
including both orientations, arbitrary offset, and all times from T.

No bound on running time uniform in the input is claimed. The
examples distinguish the blank board at D = 0 and the 23-cell highway
seed at D = 10, and check widths 10 and 9 on the latter. No statement
about entrance into the standard highway on all finite boards follows.

Run `bash check.sh` with Lean 4.36.0 from this checkout. It rebuilds
the local proof chain, checks the SHA256 manifest, and compares
the 13 axiom reports and four runtime examples. No native decision
oracle is used.
