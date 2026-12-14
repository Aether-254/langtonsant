# Compactness and finite obstructions for local time

Namespace `LangtonsAnt.RangePower.Root`. Write V(s,n,p) for visits to p at
query times in [0,n), excluding the terminal pose. Through(s,p,c,L,M)
requires c·k ≤ L·V(s,k,p) for every k ≤ M. Forever requires the same
inequality for every prefix. Coefficients are natural, c > 0 for the
compactness alternatives.

* Fix s,p. Gap means there are D > 0 and N such that
  D·(L·V) + n ≤ D·(c·n) on every window [T,T+n) of length n ≥ N.
  By `gap_iff_test` this holds iff for some M > 0 and U, every start
  T ≥ U fails at least one prefix test by M. Tile the run by failing
  blocks: each block of length at most M pays one whole unit of deficit.
  The proof allows an uncontrolled initial delay and a terminal remainder;
  `strict` takes D = 2M, N = 2(MLU + U + MLM + M).
* By `no_gap_iff` the opposite holds iff there is a state t at p with
  Forever, matching arbitrarily late snapshots of s on the exact pose
  and any requested finite list of board sites. Such a limit need not be
  an actual orbit state or have finite support. `vanishes_iff` applies
  this to c = 1 and all multipliers L.
* UniformGap means one strict gap over all initial states and sites
  (arbitrary start times are absorbed into the initial state). By
  `uniform_iff_test` this holds iff some M > 0 excludes Through for all
  finite-support canonical boards (head at the origin facing north).
  By `no_uniform_iff` failure is equivalent to Forever on some arbitrary
  canonical board. These reductions use normalization, finite query
  replay, and diagonal extraction via `Patch.Loop.snapshots`.
* `uniform_pointwise` and `uniform_finite`: vanishing upper prefix
  frequency at the origin on every arbitrary canonical board, with the
  cutoff allowed to depend on the board, is equivalent to one cutoff
  per multiplier working simultaneously for all boards, windows and
  sites, and to this **uniform** statement restricted to finite boards.
  This is not a reduction to pointwise limits on finite boards alone.

These are alternatives and equivalences, not a proof of uniform vanishing
or a numerical frequency threshold.

Replay with Lean 4.36.0 and compiled `LoopMonitor` and its dependencies:
`sha256sum -c SHA256SUMS.txt` then `bash check.sh "$PREREQUISITE_PATH"`.
The script rebuilds four strict modules and compares all 29 axiom reports.
