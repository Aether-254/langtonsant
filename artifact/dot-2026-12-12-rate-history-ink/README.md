# All legitimate observers of a finite initial board

Import `GridInk` (namespace
`LangtonsAnt.FinitePassage.Span.History.Grid`). Replay with
`bash check.sh PATH` supplying **GridRoster** and dependencies.

A legitimate observer is a tuple of thresholds containing every
initially black cell. It need not include the starting position: the
four running fronts already include that position. `same_start` and
`same_clip` show directly that adding the head to the thresholds
changes neither the observed word nor the clipped tuple.

* `unrestricted`: for any initial state the grid with the singleton
  head as baseline already covers all observers if legitimacy is not
  required.
* `least_iff`, `Least.eq`: a unique tight **head-and-ink** baseline
  exists exactly for finite initial support. `inkBase_least` constructs
  it from any support list, filtering out any spurious white cells.
* `Least.roster` and `Least.isometry`: the grid of that baseline gives
  exactly the language over **all** legitimate observers of the fixed
  trajectory, with the same Hamming/L¹ isometry on the raw inputs after
  clipping. No restriction on the onset T or length n.
* `catalogue`, `catalogue_mem`, `catalogue_exact`: for a concrete
  `FiniteState`, use the head and black list directly, without choice.
  The resulting list of untagged departure windows has no duplicates
  and its length is the product of (advance + 1) over the four sides
  of this tight baseline. Repeated black entries need not be removed.

These are languages for varying observers of a single trajectory,
not a count across all initial boards. No trajectory was evaluated.
