# Crossing capacity of a four-column strip

**A walk staying in four consecutive columns crosses any one horizontal
cut at most 21 times. The bound is sharp, even for finite initial ink.**
There is no support condition in the upper bound. A window of n moves
must include its initial and final positions in the strip.

In namespace `LangtonsAnt.Loom`:

* `Strip L s n` means `L ≤ (run s k).pos.1 ≤ L+3` for every `k ≤ n`.
  Restart at any time to analyze an arbitrary contiguous window.
* `crossings Z s n` counts steps between rows `Z-1` and `Z`, in either
  direction. `twenty_one` bounds it by 21 for every Z.
* `extremal` proves the exact crossing word at equality. Reading an
  inner column as 0 and an outer column as 1 yields
  `010001001000100100010`, regardless of orientation.
* `attaining`, `seed_finite` and `sharp` verify this cap is optimal.
  The 21-cell initial list `ink` and position (0,−1), eastward heading,
  attain the cap on cut 0 in 161 moves in columns −1 through 2.
* `band`: if the same window also stays in rows A through A+m, then
  `n + parity s ≤ 42*m + 1`, with `parity s = 1` for an initially
  horizontal heading and 0 otherwise.
* `escape`: if the four-column condition holds forever, the second
  coordinate tends to +∞ or tends to −∞, even on an infinite background.

This is a range bound and a conditional transience result. It does not
bound the final displacement of an arbitrary window from below, imply a
convergence rate in the directional statement, show that an arbitrary
walk enters a strip, or identify an eventual highway.

## Why the crossing language is finite

Inspect landings just after vertical moves. Each pair of updates then
flips exactly two adjacent cells in one row before crossing an interface.
Entry-axis parity forces two possible entrance columns there; reflect
horizontally to put them in columns 1 and 3 of a normalized row. An
optional vertical reflection puts the first entrance on the lower side.
Complement colors for odd reflection parity. `LoomTile` and `LoomStep`
prove the physical update is the 16-tile transition `fire`.

`LoomScan` lifts any even prefix at the lower interface to a sequence of
complete visits, retaining the upper word. The 58 forbidden binary factors
in `LoomData` have even lengths; for each, every legal lift from every
tile contains a forbidden factor upstairs. The checker explicitly
quantifies over legal reentries and rejects exhausted fuel. This does
not assume an infinite descent in space: `LoomWord` descends in the
number of remaining landings because the first lower event is absent
from the upper word. It permits an arbitrary initial vertical arrival.
`LoomCross` then transfers to actual steps beginning with either heading.

The second finite checker explores both ways to prepend a bit and stops
at a forbidden prefix. It eliminates length 22; adding just the extremal
word to the list eliminates length 21. The certificates and physical
fixture use `decide +kernel` with proved soundness bridges.

## Reproduction

Run `bash check.sh` here with Lean 4.36.0 on PATH. The only project input
outside this directory is the root `LangtonsAnt.lean`. A fresh temporary
build uses one Lean thread per process and treats warnings as errors. The
script also compares every printed theorem dependency against
`axioms-loom.txt`.
