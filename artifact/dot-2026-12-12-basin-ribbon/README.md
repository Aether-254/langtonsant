# Paired fresh columns: conditional seven-rate interface

Import `BasinRibbonBridge`. The exact outstanding hypothesis is
**`LangtonsAnt.Basin.Ribbon.Checked`**, not any other ribbon plan or
route theorem. This packet proves the reduction and its consequences.
It does **not** supply the two six-height machine closures. Every
seventh-rate conclusion below is conditional on that hypothesis.

## Geometry and the pending finite check

Start strictly west of X with x≥X white. Suppose the head at time N
has reached x≥X+9. All footprints below use genuine queries at
times 0 through N−1. No restriction on earlier entrance counts,
heights, period, colors west of X or future trajectory is needed.

* Unconditionally, if there are not seven distinct queried heights
  at X then all its queries fit in [Y,Y+5] for some Y (`Basin.block`).
  The earlier six-height theorem then implies the six are consecutive.
  To see why a distant pair cannot supply two of the heights, first
  split off a four-height block. Any remote pair remains monochrome
  between launches; the two tiny four-row core tables verify all
  transitions without relying on the remote pair's location.
* In that remaining six-height band define
  a=(axisParity s−X−Y−1) mod 2. The pending assertion asks for a
  closed bank for each of a=0 and a=1. A bank entry records the
  configurations on the eastern half-plane and an eight-bit set of
  heights already queried at X+1. The simulation tests every
  compatible entrance height; a run must leave the six-height
  hypothesis, return with a listed entry, or have marked all eight
  heights. No frame bound or fuel success is assumed of the ant.
* With the bank hypothesis, `Basin.Ribbon.Checked.fan` forces **all
  eight** heights Y+a−1 through Y+a+6 at X+1 if X lacks seven.
  `Checked.ladder` gives seven at X or eight at X+1, in the **same**
  prefix through N−1. It need not be the case that the eight occur
  later than the six.

## Conditional consequences

A six-height column borrows one unit from its unique successor.
The latter supplies at least eight and cannot itself be short.
`Basin.circular` charges one previous loan at most and identifies
the wrap-around debts. At a finite right boundary any loan requires
a real eight-height footprint of the adjacent column; it may not be
written off against a fictitious query at the terminal position.

* For finite-support translating tails with positive period and
  M=‖v‖∞, `Basin.Ribbon.Checked.floor`, `.pays`, `.survey_rate`
  force at least 7M distinct discoveries per sufficiently late period.
* In an arbitrary window of displacement D in maximum norm let V be
  the number of distinct queried sites and C the number of those
  black at the window start. The three single-window spoiler tests
  use the first arrivals at X+1, X+3, X+9. `Tier.paired_cost` gives

      min(1,D)+3(D−1)₊+2(D−3)₊+2(D−9)₊ ≤ V+25C.

  The initial column is charged once for D>0, each interior column
  three, with increments for depths three and nine. The last deep
  column may borrow only from its actual successor; whether or not
  this happens the partial columns are still paid. Equivalently
  for D≥9, and as a consequence for all D, `Checked.any_window`
  gives 7D ≤ V+25C+26.
* For any translating background with steady gains K,C of these
  counts from the original start, `Tier.paired_limit` gives

      7M ≤ K + [min(1,M)+2 min(3,M)+2 min(9,M)] C.

  The singly tested nine-column estimates in `Spray.seven_window`
  and `Spray.seven_limit` also keep the same bank premise.

Use `bash check.sh --direct` with the Basin, Basin-rate, Spray and
Tier dependencies prebuilt. This replays only the reductions and
small four-height closures included here.
