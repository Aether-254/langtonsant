# Embedded seeds and a speed bound for spans twelve and thirteen

The packed stride w is the number of levels, not their span. In
LangtonsAnt.Subband, `Mask w X B a b` exactly represents the cells from
column X onward with heights B through B+w−1. `project w δ b` selects
eleven consecutive levels beginning at offset δ, compacting them into
the ordinary WidthTen.CellMask representation. `gate_iff` checks for
any contained canonical seed at the current pose. Bits to the east of
the nominal six seed columns are checked too, but omitted levels are
ignored throughout. For stride 13 with aligned axes, `aligned_twelve`
identifies precisely the two allowed floors B and B+2.

The arbitrary-stride fresh-corridor verifier is in
LangtonsAnt.WhiteBarrier.SubDelay. Its paired checker is proved equal
to the reference one-step checker. The concrete tables certify the
first nine excursions at stride 13, not the full closure. The resulting
bounds are in LangtonsAnt.WhiteBarrier.SubDelay.Twelve:

* In a `Window 13 s X B N`, reaching X+8 requires at least nine actual
  east entries; reaching X+13 requires ten entries or an embedded seed.
  The window includes the ten-column preparation for the first-record
  lemma; arbitrary westward gaps are allowed outside the guard.
* For s.pos.1 < X and x_N ≥ Y in a `RectangleGuard s X Y B (B+13) N`
  with initially white eastern band `ClearBand s X B (B+13)`, let D=Y−X.
  No parity is assumed. `rectangle_rate` gives 34D ≤ N+471;
  `rectangle_seed` and `rectangle_standard` show that 38D > N+563
  suffices for a canonical seed by N and a standard southeast tail.
* `envelope`: every finite-support orbit eventually confined to the
  diagonal levels B through B+13 has 38|x_n| ≤ n+C for some C.
  This includes span twelve. `periodic_rate` gives 38|v₁| ≤ P for every
  translating period P. There is no assumption of a width-ten roster.
  Neither classification nor universal capture at these widths follows.

## Reproduction

Compile the import closure of LocalRectangle, including that module.
Use absolute directories on LEAN_PATH and Lean 4.36.0. Then:

    bash check-layers.sh /absolute/path/to/fresh-workdir

The untrusted Python generator rebuilds 44 modules whose bytes are
checked by Twelve-SHA256SUMS. Only checked Lean transitions and proofs
are used. The nine launch layers require the following cutoffs:

    launch       1  2   3    4    5    6    7     8      9
    cutoff       1  2   3    5    6    6    7     8     13
    input rows   1  4  17   44  104  229  498  1082   2350

Only layer nine permits stopping at a projected seed. Timeout and
premature progress are failures, never successes. Reference time
excluding prebuilt imports: about 90 seconds for the 44 generated
modules, plus the four handwritten files, one Lean thread.
