# Terminal ink, duration and signed turns

Entry point `import EndBook`, namespace
`LangtonsAnt.RangePower.Root.TraceBook.Endpoints`. Use Lean
4.36.0 with compiled `TraceBook`, `TimeReversal`,
`PeriodicGrowthResidue` and their dependencies on an absolute
colon-separated LEAN_PATH:

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

For a window of n queries at times T,…,T+n−1, the terminal
board is taken at T+n. The terminal position is not counted.
Take s to be the state at the window's start.

* `terminal` transfers the exact short-trace grid to terminal
  black counts: with at most m≤18 queried sites and terminal
  black count at most M, a finite initial board is possible
  iff n≤chart(m,M). For instance 55 queries on ≤18 sites
  need ≥7 terminal black cells, and seven suffice. This is
  **not** the grid for imposing both budgets simultaneously.
* `turnBack` shifts the usual reversal by one step, keeping
  the board unchanged. This reverses all n queried positions
  (`point`), preserves the number of distinct sites and
  every spatial tally (`same_range`, `same_tally`), and
  restores the original board after n steps (`unwind`).
* On every board, finite or not, G = right turns minus left
  turns equals the local increase in black count on a
  duplicate-free cover. If n queries fit m≤18 sites,
  `turn_price` gives n≤chart(m, floor((m−|G|)/2)) using
  natural subtraction. Apply the initial and terminal
  estimates for both colors; one of those four populations
  must be small.
* At n=cap(m), each color occupies ≥ink(m) sites from the
  cover at each endpoint. Thus |G|+2 ink(m)≤m. Parity at
  m=18 then gives |G|≤3 throughout the whole grid. The
  initial and terminal headings agree iff G=0 (`maximal`).
  In particular a 55-query window fitting ≤18 sites ends
  with |G|=1 or 3. On ≤16 sites a return to the same
  heading with G nonzero has length ≤44 (`nonzero_sixteen`).
  No optimality is claimed for these signed-turn bounds.

This proof adds no numerical search. It uses the independently
checked initial-budget profile.
