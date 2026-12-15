# Exactly 28 common reads between two opposite time directions

`LangtonsAnt.Bilateral.Overlap s n` asks for a standard future
that already translates in position and heading from time zero,
both for s and for the release reversal
`TimeReversal.reverseC (run s n)`. The outward laws are initially
allowed any positive periods and drifts. The two views of the orbit
share **n+1 read instants**, including both endpoints, and n edges.
The backward view reads the complement in reverse order.

* `upper`: **n ≤ 27**, even for arbitrary initial boards.
* `attainable`: a finite start exists iff n ≤ 27.
* `extremal_cycles`, `opposed`, `extremal`: at equality, both
  outward read streams start with canonical offset **49**. Each first
  reaches fixed standard phase zero exactly **55** updates after
  its own starting point. The two outward 104-step drift vectors are
  opposite. This is stated for equality in the overlap bound, not for
  shorter overlaps or for standard tails separated by a transient.

## Why the bound is sharp

Any translating law that precedes a standard future already has the
104-step standard word up to cyclic shift. Equal 28-bit words, one
forward and the other complemented and reversed, force both offsets
to be 49. The kernel compares the two families of 104 windows. A
29th common read would give a second 28-bit window with the forward
offset advanced by one.

For attainability, `twin` is an explicit duplicate-free list of
30 black cells with the head at (0,0) facing west. The first 263
moves are checked against the phase-49 stream and lead to the
release guide translated by (−5,2) on its whole protected half-plane.
The entire reversed state at time 27 is the original state rotated
180° about (3/2,3). This gives outward translations (−2,−2) and
(2,2), with **full-board** reflection at the ends of the witness.
No symmetry of the unobserved ink is required for the upper bound.

## Replay

Run `bash check.sh` in a Lean 4.36.0 checkout. It builds the three
release entry points, rebuilds the `onset-pairs` prerequisite from
source, and compiles the new modules and theorem audit.
