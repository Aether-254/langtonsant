# A Hamming budget with disjoint charges

Import `RibbonSlope`. Run `./check.sh "$SEARCH_PATH"` using absolute
paths containing `RibbonRawBare` and its transitive imports. This
builds seven modules in a fresh directory and checks all axiom
logs under Lean 4.36.0. The namespace is
`LangtonsAnt.FinitePassage.Span.Ribbon.Charges`.

Here E is the number of **actual** disagreements of the historical
records at t,...,t+n−1 with the chosen beat phase p. The rules use
an initial ink rectangle. They are not a correction guarantee for
external noise.

## Locating a pin (no audit premise)

* `protect_index` starts at phase p mod 104 = 14 with both historical
  spans ≥52. It takes **n charge indices**, where
  260·spent(n)+520≤n, and needs **n+34 observed departures**.
  Even indices i charge offset i+2; odd i charge i+34. Thus a
  520-index block charges offsets 2,4,...,520 and 35,37,...,553.
  The last is offset 553, so the block needs 554 departures.
* The target first mark is at t+90. Its failure charges index 88 and
  permits a skip of 104; otherwise at most one charged mismatch
  permits a repair in the bracket on the same parity. Failure then
  pays at least two charges for a skip of 520. The map from indices
  to offsets is injective and commutes with even shifts, so
  `spent_split` is exact for any mixture of the two skips. The
  observations may overlap; the debits do not.
* `protect_wide` is the separate physical-length statement: for
  WideAt and p mod 104 = 14 it suffices that n≥260E+554.
  `spent_le` controls the incomplete last band using n−34 indices.
* `protect_start` pays for attaining the spans: a clean 104-block
  adds two units to each axis, and a block with a mismatch pays
  for itself. `protect_align` accounts for at most 103 leading
  departures. Without span or phase assumptions, `protect_prefix`
  finds a pin inside the first 260E+3361 departures whenever n is
  at least this long, since 554+103+26·104=3361.

A pin starts at t+r, (p+r) mod 104 = 0. It includes the broad guard,
the terminal `EndPanel` and all early departures. Its last required
departure has offset r+451; the prefix needs r+452 ticks.

## Conditional consequences

Under the separate `Plans` premise, `Pin.tail` gives exact beat
agreement from r onwards, a translating pose at t+r+417 and standard
read phase at t+r+426. `stable` fixes the defect count beyond the pin
start bound, and `phase` synchronizes any two qualifying observations.
`phase_iff` and `standard_iff` give fixed-phase and existential
equivalences. On a nonstandard trajectory, `rate` gives n≤260E+3360
for all windows and phases; `wide_rate` gives n≤260E+553 for WideAt
at relative phase 14. No claim of optimality or exhaustive numerical
verification of `Plans` is made by these seven files.
