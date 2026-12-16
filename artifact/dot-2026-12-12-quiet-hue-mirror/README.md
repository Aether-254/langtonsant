# Half the physical roster and an exponential saving at linear caps

Import `QuietHueMirror`, namespace
`LangtonsAnt.BlackCountBound.Sluice.HueMirror`. With Lean 4.36.0
run `bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietHueMarks` and its dependencies. This rebuilds the modules in
a fresh directory and compares all public axiom reports.
Verify files with `sha256sum -c SHA256SUMS.txt`.

## Why no reflection bit is needed

The reference is the arbitrary time-zero board. At times [a,a+n]
we ask for the Hamming distance to it, so n transitions produce
n+1 snapshots. Each read word with a black first bit can be
complemented: reflecting the path and complementing colors gives
another legal word of the same length and discovery count.
The reflection need not preserve finite support; the read
dictionary allows arbitrary boards.

This replaces the tape **only**. The original endpoint membership
mask is retained. Its indexing and the visit parities depend on
query coincidences, which reflection preserves. Hence decoding
requires no bit to say which orientation was used. `shared`
reconstructs with one symbol all totals and all membership bits
at queried sites, given the selected endpoint side, its scalar
distance H, a public cap k≥H and relative times, just as for
`QuietHueMarks`. With both scalar endpoint distances, the smaller
one is chosen automatically by `limited`; no pose, clock or
reference-color list is needed.

For n>0, `halved` proves an exact factor two in the roster size,
not merely its Calyx upper bound, including the mask charge at
each word's own discovery count. At n=0 the one empty entry
remains. The size is never claimed to be physically minimal.

## Linear caps

Let S(n,k) be the smaller roster size. For each integer t≥1,
`price`, `volume_tilt` and `tilt` prove

    (10t)^n S(n,k) ≤ 7 · [17(t+1)]^n · t^k.

`rate` packages general block and rational comparisons. Two
instances, valid for every a and every initial ant board:

* If either endpoint distance is at most floor(n/27), `rational`
  allows floor(7 · (249/125)^n) symbols. Here 249/125=1.992<2.
* If either distance is at most floor(n/32), `sparse` suffices
  with n+3−floor(n/32) bits. This bound improves on n bits once
  floor(n/32)>3; it is not meant to optimize short brackets.

These are upper bounds for **one shared message** in the two
scalar endpoint model of `HueMarks.Limited`. No optimal rate or
efficient implementation is asserted.
