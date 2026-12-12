# The board determines the ant

Run `bash check.sh` in this directory (Lean 4.36.0). The only direct
release import is `PeriodicGrowthResidue`, specifically its one-step
mod-four potential. All new statements are in `LangtonsAnt.BoardTrace`.

## Results

* **No repeated boards and no one-flip shortcuts.** For every initial
  board, including infinite ones, `board_injective` says equal snapshots
  occur only at the same time. `board_induced` says two snapshots differ
  by a single cell **iff** their times are consecutive. Thus the board
  projection is an induced path in the Hamming graph of binary boards.
* **Constructive recovery.** Given a reference state s, a later board c
  and a duplicate-free list xs covering all changed cells, the executable
  function `readHead s c xs` returns the later position and heading.
  `readHead_run` proves correctness. No elapsed time is supplied and the
  decoder need only sample the two boards on xs. It scans 2(|xs|+1)
  stripes in each direction, independently of the distance from the origin.
* **Displacement bound.** Define M = 2p − e, where p is the head position
  and e its unit heading vector; M is twice the midpoint of the incoming
  edge. For any pair of times, `midpoint_window` shows
  `max(|ΔM₁|,|ΔM₂|) ≤ Hamming(board₁,board₂)`.
  This bound is attained for any single step. For finite supports their
  two black counts also suffice (`black_displacement`).
* **Individual stripes.** Every column strictly between the two head x
  coordinates, and every row strictly between the y coordinates, has
  signed checkerboard change 2 modulo 4 (`crossed_residue`). If initially
  white on that stripe alone, two distinct black cells of a common
  checkerboard parity are present there at the later time
  (`crossed_white_pair`). Here and throughout, `false` indexes columns
  and `true` rows.

## Proof sketch

Specialize the release's mod-four potential to a single stripe at X.
Its change plus the checkerboard-signed board change vanishes modulo
four, by induction allowing omitted cells that flipped an even number
of times. Folding the head residue 0,1,2,3 to 0,1,2,1 gives precisely

    clip(M,X) = max(M+1−2X,0) − max(M+1−2(X+1),0)

on the relevant axis. A stripe's change in clip is bounded by its number
of changed cells. Summing telescopes to the midpoint bound and also gives
an algorithm for decoding M. The conserved axis parity distinguishes the
two reversed poses that otherwise share an edge midpoint.

Equal boards would now force equal states, contradicting escape from a
finite set. For a single-cell change the arrival axes must differ. Each
stripe with unchanged cells has unchanged clip, and the unique odd stripe
on the corresponding axis identifies one coordinate of the changed
cell. Together with the midpoint bound and axis parity these coordinates
place the change at one of the two head positions. Applying one step at
that position and using board injectivity gives consecutive times.

These are unconditional finite-window statements, not a proof that an
arbitrary finite-support orbit has a periodic tail.
