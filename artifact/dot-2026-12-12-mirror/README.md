# Oblique classification up to normalized width thirteen

For any finite-support board, any positive integers a and b, and any
eventual strip B ≤ a·x + b·y ≤ B + W, the following are now checked:

* If a > b, then 14a ≤ W + 13(a−b) + gcd(2a,a−b). In particular W ≥ 14b.
  Equality requires (a−b) | 2b.
* The independent east-facing refinement gives the same inequality with
  a and b exchanged when b > a. All unequal slopes satisfy W ≥ 14 min(a,b),
  and equality requires |a−b| to divide 2 min(a,b).
* If W < 14 min(a,b), then a = b and the tail is a **standard highway**.
  In particular, allowing any quarter-turn and any positive normal under
  the bound W ≤ 13 min(a,b)
  characterizes eventually standard finite-support orbits exactly.

The degree of freedom in choosing a,b does not weaken this classification.
The proof does not establish that every finite board eventually enters one
of these strips, nor does it classify general normalized widths ≥ 14.

## Proof

The new finite detector looks *south*. Antidiagonal reflection reverses
chirality, so colours are complemented. The reflected half-plane is
initially black. It is not finite support, and the argument never assumes
that it is.

1. `MirrorCheck` defines the checker. Index i in the even-lane dictionary
   represents height i−1. A row stores a complemented binary suffix and
   six sets of possible actual first-column masks. Two-step transfers use
   the existing bit-vector bucket proof; suffix replays reject timeouts,
   including attempts to read beyond the evidenced horizontal range.
2. `MirrorTracks`, `MirrorSeed`, and `MirrorReplay` interpret those operations
   on the physical orbit. A checked 52-pair seed returns with a shift of
   two and the **entire** forward half-strip restored. From then on the
   weight stays bounded. No claim that a finite read prefix by itself
   suffices is used.
3. `MirrorColumn` and `MirrorStable` prove that a passing table forces a
   permanent strip on first passage. Every intermediate step is bounded,
   not only the renewal states. `MirrorGeometry` removes the two parity
   rims on the southward interval [X−2,X+11]. Only the left halo costs a
   column: at the right edge all earlier cells were already under the
   first-passage bound. Phase-locking this interval gives the gcd cost.
4. `MirrorSteep` transfers the result back to positive-normal tubes.
   `FlatRectangle` and `FlatLower` remove the east-facing right halo by
   first-entry parity, using the previous checked footprint as-is.
   `MirrorReduction` combines both tilt directions with the independent
   span-thirteen classification. `MirrorCertified` discharges the table
   hypothesis and proves the public consequences, including the empty
   unequal word lists and a reduction of both families of remaining
   checks to widths strictly above thirteen. These are symbolic results,
   not evaluations of the huge shape classifiers.

## Reproduction

Use Lean 4.36.0, a C++17 compiler, Python 3.10+ and bash. Give a
colon-separated absolute LEAN_PATH containing `TenRosterDict`, `TiltTests`,
`ShallowCertified`, `CertifiedWidthTwelve` and their transitive dependencies.
The latter two include the existing large generated east-facing dictionaries.
Use an empty output directory:

```sh
bash check.sh "$prior" /absolute/path/to/new-mirror-build
```

The generator and build scripts are untrusted. The deterministic rows file
is pinned by SHA-256. The kernel validates all 62,309 rows in 487 chunks
(32 rows per reduction, normally four reductions per chunk). 50,137
distinct lane values are shared. The generator visited 1,710,966 waiting
masks; no numerical claim about those execution statistics enters a proof.
The checked object is closed under all possible launches in represented
states. No equality with an intended enumeration is needed.

The proof uses no native decision tactic. Generated modules use
`decide +kernel`. The script checks the axiom report against `axioms.txt`
and keeps both the binary outputs and logs for inspection. The generated
files are reproducible and are not committed.
