# A lower triangle of depth nine

For a finite-support orbit eventually in B ≤ ax+by ≤ B+W with a>b>0,
**15W ≥ 218b**. Equality requires (a,b,W) to be a positive multiple
of (17,15,218); this is not an existence assertion. Combined with the
earlier crown obstruction, among unequal positive normals the only
remaining candidate at 2W ≤ 29 min(a,b) is a multiple of (4,5,58).

Public statements: `Tube.steep_wedge`, `Tube.wedge_equality`,
`consistent_steep_wedge`, `Test.classify_below_wedge`. As a separate
consequence, `Wedge.rim_counts` gives a seventeen-column lower
coverage bound on a nonstandard translating span-fourteen diagonal
tail. The upper count retains its eighteen-column guarantee. No
classification of span fourteen is asserted.

## Mechanism

* The lower staircase has coordinates 0 ≤ h ≤ x ≤ 9, with vertical
  arrivals at even h. Prior to a first hit at h=0 and before reaching
  x=10, the only external ports are southbound at (h,h) for even h.
  The (0,0) entry is already at the permitted side of the floor.
* For each of the four other ports the kernel checks a list of 5,358
  proposed board masks. A local episode must leave toward the record,
  return to an admitted mask, or hit the floor in columns 0 through 4.
  The tree split points and mask generator are untrusted. There is
  no timeout fallback: exhausting the 80-step fuel is a failed check.
* Applying this at X+7 through X+16 protects columns X+12 through
  X+16. A first hit at X+11 would immediately turn west through the
  lower guard. Thus the asymmetric finite detector needs only X−6
  through X+10 for the floor. Its upper guard remains X through X+17.
* For c=a−b>0, the new placement yields
  16b ≤ W + 10c + gcd(2b,c). Combining this with the first-exit price
  14a ≤ W + 9c + gcd(2a,c) yields the stated numerical bound.

## Reproduction

Use Lean 4.36.0 and Python 3.10+. Supply an absolute colon-separated
LEAN_PATH containing `CrownCertified`, `GapResidues`, the generated
dependencies of the record and wall packages, and their transitive
imports. Give an empty build directory.

```sh
bash check.sh "$prior" /absolute/path/to/new-wedge-build
```

The 32 generated proof chunks use only `decide +kernel` reductions.
For downstream imports include the new build and its `generated`
subdirectory in LEAN_PATH.
