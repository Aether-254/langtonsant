# Finite active-spacing marker and early singleton clearance

In `LangtonsAnt.Bilateral.Active.Short`, `certified` verifies
`Cadence.Test 85`. The two conditions are:

* Every positive first visit on the blank trajectory at index
  **strictly below 85** lies among 34 archived singleton
  coordinates and the corresponding singleton recovers.
* At each shift d=1,…,85 some j in [0,85) has different blank
  reads at j and j+d. The test uses one list of 170 blank
  position/read pairs at indices 0 through 169 inclusive.

The position check covers all indices 0,…,84, including
revisits. Its roster also contains the origin. Index zero is
not a positive contact, and a later visit to the origin cannot
be a first visit. No C0000 proof is needed; C0035 and all later
cases are absent too. No contact clearance at 85 is asserted.

## Consequences

* `lower`: any immediate singleton screen must have first contact
  at least 85. The upper bound remains strictly below 13,952.
* `gap`: any two timestamps with at most one currently black site
  queried now or later in a translating suffix differ by at least
  **86**. No finite support or standardness assumption is made.
* `thin`: every orbit admits C bounding the number z of these
  cap-one times in each n-step interval by 86·z≤n+C.
* `bound`: for a nontranslating orbit the upper Banach density of
  cap-two timestamps is at most 1/86. Precisely, for each natural
  H, all sufficiently long intervals satisfy H·86·z≤(H+1)·n.

No conclusion that all singleton starts recover, no stronger
contact threshold and no eventual absence of cap-two hits follow
from this packet alone.

## Replay

Use Lean 4.36.0. `ShortOriginals.sha256` pins the full 56-module
public closure of the 34 original singleton proofs, including 19
modules already covered by active-phase. `ShortAdded.sha256`
lists the 37 extras in dependency order: three checker modules
and C0001 through C0034. No release source is changed. The checked
products of these original modules were reused, not rerun, for
this extension. Only the short blank-prefix marker is new numeric
trajectory work. The remaining proofs are symbolic.

* `bash prereqs.sh RELEASE_ROOT` checks the pinned public input
  bytes. Supplying the two optional arguments PHASE_LEAN_PATH and
  NEW_DIR also rebuilds those 37 extra inputs, serially; this
  optional original-certificate replay can require several GiB.
* `bash check.sh "$LEAN_PATH"` takes absolute compiled paths to
  `ActiveCadence`, the archived cell modules, and their dependencies.
  It checks the new table, its implication, and all 47 axiom
  reports, including 37 checks of reused declarations.

The original cell files deliberately use their own long individual
recovery trajectories. Those compiled inputs, distinct from the
new 170-read marker, must not be mistaken for new runs of length
170 or misrepresented as a proof about later untested cells.
