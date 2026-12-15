# Rigidity, realization and least periods at two discoveries per drift column

Import `BasinFordReport`, namespace `LangtonsAnt.Basin.Ford`.

## Exact characterization

Let a translating suffix start at time T with **positive** period P
and drift v. Write M=‖v‖∞. Let K and C denote the steady P-step gains
of the number of distinct queried sites and of those black at the
original start, respectively. No finite-support assumption is needed.

* `bound`: 2M ≤ K ≤ P.
* `iff_period` and `stride_iff`: K=2M iff P=2M iff every two ticks,
  starting at **every** instant of the given suffix, advance by one
  along the signed dominant axis (horizontal on ties).
* In that case `injective` makes the suffix trajectory self-avoiding
  from its very first query. `color_gain` gives **C=M**. The projected
  dark residue count is exactly M (`saturation`).
* `impossible_finite`: these equality cases cannot have finite initial
  support. They do not supply any counterexample to a finite-board
  conjecture.

At equality each column residue of the full displacement has exactly
two labels. The rank-zero gate rules out a third queried height in
every sufficiently far column. A two-site column crossed from the west
must have opposite initial colors: equal colors would block every
eastward passage. Each query in that column toggles equality of the
two colors, and horizontal/vertical entry toggles the same predicate.
Thus **every horizontal arrival**, from either side and at either
height, sees opposite colors on the pair, including the first launch.
The next two turns cancel. This handles any returns from the east
without assuming that a first successful passage was immediate.

`march` is aperiodic: unbounded eastward motion and at most two
queried heights at every sufficiently far column suffice for an
eventual east stride. On a translating suffix the stride propagates
back to the stated onset by periodicity. Color balance is counted
starting at a horizontal entry, then transferred to the original
steady gain.

## Attainment on infinite boards

`Weave.seed b` programs **any** sequence of signs b. At even
time 2k the head is at (k,H_k) facing east. At odd time 2k+1 it is
at (k,H_{k+1}), facing north if b_k and south otherwise, where H₀=0
and H_{k+1}−H_k is +1 or −1. The two reads are b_k and its complement.
Exactly one black site is placed in each nonnegative column: at H_k
for a north step and H_k−1 for a south step. `Weave.entry`,
`.odd`, `.colors`, `.range` and `.black_pairs` prove the exact
pose, heading, reads, no repeated queries and one initially black
query per pair. No finite simulation is used.

`realize` and `exact_iff`: an equality realization with prescribed
signed v exists precisely when v is nonzero and its two coordinates
have the same parity. Rotate v to (M,y), prescribe (M+y)/2 consecutive
north choices followed by the remaining south choices, repeat, then
rotate the whole initial state back.

`minimal_iff`: such a realization can have 2M as its **least positive
translating period**, even allowing later onsets and arbitrary other
drifts, precisely when in addition |v₁|≠|v₂| or M=1. Off the diagonals
the two nonempty blocks force **every** translating period of the
constructed model to be divisible by 2M (`Weave.minimal`). On a
diagonal both signed coordinates attain the unit two-tick stride,
forcing a two-step translating period on the original suffix for
every equality case (`diagonal`).

Use `bash check.sh --direct` with the prior Basin, Tier and Screen
dependencies prebuilt, or `bash check.sh` in a checkout exposing
their modules to Lake. The paired seven-rate tables are not used.
