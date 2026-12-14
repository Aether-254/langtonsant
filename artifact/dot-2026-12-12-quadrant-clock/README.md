# Odd quadrants force four visits per restored site

Run `bash check.sh` here in the release tree with Lean 4.36.0. The script
builds the project imports and sibling prerequisites, checks this packet
with warnings as errors and compares the full 42-entry axiom report.
Namespace: `LangtonsAnt.ReadClock.Quadrant`.

## A geometric consequence for arbitrary starting boards

Consider n steps and a closed northeast quadrant Q based at p. Suppose:

* Both endpoint head positions lie outside Q. The intervening path may
  be anywhere.
* The cells of Q with **different endpoint colors** form an odd-sized
  set D. In particular this means an odd number of final black cells
  if Q was initially white.
* Every q in D satisfies q.x ≥ p.x + w and q.y ≥ p.y + h, where w,h
  are natural numbers. Thus the first w entire columns and h entire
  rows of Q are restored, not just their intersection.

Then, writing H for the **global** endpoint Hamming distance,

    n ≥ 4wh + 2(w+h) + H ≥ (2w+1)(2h+1).

`full_area` accepts any list of distinct changed cells for H.
`odd_area`, `fresh_area` and `isolated` give the product bound for
general, initially white, and singleton-change quadrants respectively.
No finite-support premise is needed: every finite segment changes
only finitely many cells.

The larger charge is local. Put the origin at p. Each site of
[0,w) × [0,h) has all four port counts equal to **2 modulo 4**
(`blank_block`). Hence it saw at least four visits, even though it
was restored and its local time is zero modulo four. At exactly four
visits every pair of adjacent ports occurs once; otherwise there are
at least eight (`four_or_eight`). The strips {w} × [0,h) and
[0,w) × {h} each require at least two visits per site (`rim_paid`).
`footprint` charges these sites and D inside Q alone. The bound does
not assume that previously occupied sites remain occupied.

## What can be read from two snapshots

Port counts refer to turns at times 0 through n−1. Each turn uses
one horizontal and one vertical port. Thus the initial virtual
arrival is included and the terminal arrival is not. `port_rule`
reads the west or south count modulo 4 by a signed sum over Q with
two small endpoint corrections. For the west port, the bottom ray
has coefficient +1 at horizontal-arrival sites and −1 at vertical
ones, and all cells strictly above it in Q have coefficient 2.
For the south port use the left ray instead. Only changes in Q
must be covered. The two other ports are read at the far end of
their edges with the corresponding incoming-port corrections.

For the executable decoder `readPort`, the initial state, final
board and a duplicate-free finite cover of all changes suffice.
The final pose is decoded, not supplied (`port_run`).

At any site, let A and B count two adjacent ports, T the total local
time, and C the signed bit difference, with sign + for the horizontal
arrival axis and − for the vertical one. For the number F of turns
through that particular pair, `turn_table` proves the exact identity

    4F + T = 2A + 2B ± C,

with + for the southwest or northeast pair and − otherwise. If one
horizontal and one vertical port are both unused then T ≤ 1. This
excludes one deceptively small lift of the four port residues.

`fee` uses the larger of the two opposite-port residue sums. If it
is 2 or 3 and each axis has a zero residue, it charges four more.
`portLower` sums over arbitrary distinct probe sites, then rounds up
to the elapsed class modulo 16. It is never smaller than the earlier
site-residue estimate on the same probes and never exceeds n
(`portLower_run`). This is a lower bound, not a reachability test.

## Kernel-checked examples

* From the blank board, a ten-change snapshot reached after 32 moves
  has site-only rounded estimate 16 but port charge 32 on the same
  sixteen probes. `Sample.requires` and `Sample.reached` verify the
  lower bound and attainment independently.
* In a 28-move segment only (1,1) changes in the nonnegative quadrant.
  The counts at (0,0), (0,1), (1,0), (1,1) are exactly 4,2,2,1
  (`Sample.one_change`, `Sample.tight_patch`).
* A 41-move segment gives nominal charge 3 at the origin; the
  concentrated-pair correction raises it to the actual 7 visits
  (`Sample.concentrated_case`).
