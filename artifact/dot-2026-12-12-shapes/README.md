# Exact finite spatial tests for translating tails

Namespace: `LangtonsAnt.Oblique.Test`. These are exact decision
**reductions**. Except for one small regression we do not evaluate
them. In particular we do not claim either uniform chord capture or
success at unbounded widths.

## Main reductions

`highway_iff_separated` proves

    HighwayConjecture ↔
       chordCapture
       ∧ (∀ H, anyUnequal H = false)
       ∧ (∀ W, diagonalCheck W = true).

* `chordCapture` means each finite-support orbit has some finite bound
  on the geometric lengths of all horizontal and vertical chords of
  its visited set. It is equivalent to non-axial translation for every
  such orbit, by the preceding oblique package. The bound may depend
  on the initial state.
* `anyUnequal H` is **one finite Boolean** for all strictly oblique
  slopes of normalized width at most H. It is true iff a finite-support
  state has a tail in some
  B ≤ a·x+b·y ≤ B+H·min(a,b), with a,b **arbitrary positive unequal**
  integers (`anyUnequal_iff`). The search does **not** loop over
  unbounded normal vectors. Every retained word has a finite-support
  realization that is not eventually standard (`realize_unequal`).
* `diagonalCheck W` classifies finite-support tails confined to an
  x+y interval of span W. The other diagonal orientation is included
  by rotation of the initial state.

`genuine_iff` further proves that some finite-support translating
highway with unequal nonzero absolute coordinate drifts exists iff
`anyUnequal H` is true for some H. This equivalence includes all
orientations. `highway_iff_chord_checks` gives a shorter equivalent
reduction using chord capture and a single family of finite chord
classification checks.

## Individual exact decisions

* `tube_exists_iff`, `tube_classify_iff`: existence and classification
  at a **fixed** positive integral normal and fixed width.
* `cone_exists_iff`, `cone_classify_iff`: the corresponding tests for
  weighted comparable diameter (northeast pairs only), without any
  common affine wall or prescribed direction.
* `chords_classify_iff`, `chords_suffix_iff`: classification with a
  fixed bound on both axis-aligned chord lengths. It is equivalent to
  impose the bound on the entire orbit or require it only on a suffix,
  since the claim is quantified over every finite-support state.
* `all_chords_iff`: success of all finite chord tests is equivalent
  to standardness of all non-axial translating tails.

## Why the checks are exact

1. For a proposed cyclic word of positive length P with displacement v
   and a chosen orientation, form the P normalized phase positions.
   Every pairwise displacement on the infinite translating trace is,
   up to sign, z+k·v for some phase difference z and integer k≥0.
   Both coordinates of z have absolute value <P by unit-speed travel.
2. `ShapeSamples` and `ShapeTrace` reduce all times to P³ tests:
   two phases and 0≤k<P, plus a drift test. For k≥P a non-axial
   translation changes both coordinates by more than the original
   phase difference, so no axial chord survives. Opposite signs
   similarly exclude comparability. For a tangent translation the
   transverse linear functional is unchanged.
3. `ShapeCandidates` extracts a cyclic word from a tail using the
   effective period bound for the requested shape. Conversely, the
   checked `ConsistentWord` realization, oriented to the selected
   starting direction, realizes every accepted word on a finite-support
   board. `ShapeStandard` checks a full common period against cyclic
   shifts of the certified standard read word.
4. At normalized width H the unweighted comparable diameter is at
   most H. The oblique pumping theorem therefore bounds P by
   `periodCap 0 H` **independently of the slope**. Exact tangency yields
   a·|v.x|=b·|v.y|, so the intrinsic normal (|v.y|,|v.x|) gives
   the same scaled width test. `ShapeNormal` proves the integer
   rescaling; `ShapeUnequal` computes the normal from each candidate.

The finite word list is intentionally elementary and may be gigantic.
No practical complexity claim follows from decidability. The closed
regression test checks periodCap(0,1)=6 and anyUnequal(1)=false by
kernel reduction.

## Reproduction

With Lean 4.36.0 run `bash artifact/dot-2026-12-12-shapes/check.sh`.
The script builds `+PeriodicWordReduction` only, then checks the
required strip, effective and oblique modules and this package from
source in a temporary directory. It compares all 27 axiom reports with
`axioms.txt`; every report uses only a subset of propext,
Classical.choice and Quot.sound. Verify the package locally with
`sha256sum -c SHA256SUMS.txt`.
