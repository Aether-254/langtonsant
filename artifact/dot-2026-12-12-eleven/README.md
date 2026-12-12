# Twelve launches per fresh cut in rank span 32

For q = true use x + 3y, and for q = false use x − 3y. If a finite-support
orbit translates by (m,n) in period P with m > 0 while confined to an
interval of width 32 in either of these ranks, then **46m ≤ P**.
In particular a consistent cyclic word of drift (3,±1) and P ≤ 137
cannot have rank span ≤ 32. This package does not assert an upper bound
on the span of arbitrary translating orbits.

Public results in `LangtonsAnt.Oblique.Eleven`:

* `twelve`: at least 12 arrivals from the west at any initially fresh
  vertical cut after which the ant remains on the east side. Its
  internal `rank false` is 3y − x.
* `clock`: the bound on periods of finite-support orbits in physical
  coordinates, from any onset T.
* `word_clock` and `word_no_short`: the corresponding one-period tests,
  using `tilt false = x − 3y`.

## Proof

Translate rank so the possible east arrivals lie in a fixed residue
modulo six, using the ant's invariant heading parity. Depending on phase,
either five or six launch heights suffice. At a fixed horizontal
coordinate, rank uniquely identifies a site. The kernel checker
`ElevenMachine` packs a column in 44 bits and replays two turns at a
time, with the intermediate rank checked too. There is no cap on the
number of columns in the board model.

The Python generator proposes four finite families of pre-launch pairs
(mask, number of prior entries):
13,379 for plus/six, 17,918 for plus/five, 12,621 for minus/six, and
19,588 for minus/five. Each initial zero mask is checked. For every
admitted pair and port, the kernel proves that the scan leaves the rank
guard or returns west with an admissible mask at the next count. On the
eleventh entry a west return is still mandatory, but the returned board
need not belong to a finite table.

`ElevenFrame` through `ElevenEscape` prove the geometric embedding and
the strict progress of left-of-cut times. If there were at most eleven
entries, such times would be arbitrarily late, a contradiction.
`ElevenCount` partitions the total number of east steps by cut and
derives their time budget. `ElevenClock` sums over all fully passed
fresh cuts in a long block of periods. This removes the initial and
terminal boundary errors without requiring crossings to be uniformly
distributed among cut residues. `ElevenWord` applies the result to
the finite-support realization of a cyclic word.

## Reproduction

Use Lean 4.36.0 and Python 3.10+. An absolute dependency LEAN_PATH
containing the original `Front-Bprime/BarrierTree` and its transitive
imports is sufficient. No other oblique, endpoint, or drift packages
are required. The output directory must be empty.

```sh
bash check.sh "$prior" /absolute/path/to/new-eleven-build
```

The 512 generated proof chunks are compiled serially, with reductions
by `decide +kernel`; generation does not form a trusted oracle.
The audit checks the closed results and their intermediate lemmas.
