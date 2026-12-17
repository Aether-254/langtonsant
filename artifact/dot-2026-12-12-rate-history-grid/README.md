# Exact Hamming geometry of record windows under varying thresholds

Import `GridRoster` (namespace
`LangtonsAnt.FinitePassage.Span.History.Grid`). Replay with
`bash check.sh PATH` supplying **HistoryCount** and dependencies.

Fix **one trajectory**, any initial baseline tuple z, and departures
T,...,T+n−1. An observer p may enlarge the initial thresholds of z
independently in any of the four directions (`Covers p z`). Only the
resulting n **untagged** record bits are observed, without the direction
or position of any record.

Let A and B be z's historical front tuples at times T and T+n. Clip p to
the four closed integer intervals between the corresponding coordinates
of A and B (`effective`, reversing the order at west and south).

* `isometry`: the Hamming distance of two such words is exactly the sum
  of absolute differences of the four **clipped** thresholds. The proof
  splits the running front distance at T into the clipped gap and the
  distance left at T+n, then uses the exact telescoping ledger.
* `congruent`: equal words iff equal clipped tuples. `unique` gives the
  unique canonical initial observer for a word: the clipped tuple itself.
  Conversely each tuple in the grid can be used **as initial thresholds**
  and is unchanged by clipping (`Panel.covers`, `Panel.canonical`).
* `roster_mem`, `roster_nodup`, `roster_length`: mapping the four-way
  interval product to words enumerates exactly the possible outcomes,
  without duplicates. If the four side advances over the window are
  W,E,S,N then their number is **(W+1)(E+1)(S+1)(N+1)**. This includes
  zero advances and empty windows.

This is not an inverse for the raw initial thresholds. The grid and
isometry are relative to a common trajectory, baseline and window;
there is no claim to recover the trajectory from the bits. No finite
ink, valid initial enclosure or translating-tail premise is needed.
If z covers the ink, so do all the listed observers. Choosing a minimal
legitimate baseline is a separate problem.
