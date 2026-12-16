# Recovering a standard highway from historical records

Import `RibbonVerified` and `RibbonCompactVerified`. Namespace `LangtonsAnt.FinitePassage.Span.Ribbon`.
The only input assumption shared by the physical criteria is an
`InkRectangle s a b c d`: all initially black cells lie in the
indicated rectangle. A bit records expansion of the full historical
enclosure at a **departure** tick. It contains no turn, color,
direction, axis or coordinate. The phase-94 word has marks at
0, 14, 47 and 57 modulo 104.

## Certified consequences

* `routes_verified` and `verified` supply the earlier `Routes` and
  `Eight` premises. They impose no additional hypotheses.
* `Certified.signal`: eventual equality with the standard record word
  iff a standard diagonal highway occurs. An aligned pulse from time t
  gives standard reads from t + 23·104 (`Certified.aligned`).
* `Certified.short`: at t ≥ 4 and both historical spans ≥ 37, one
  464-tick phase-94 match implies 104-step translation from t+417,
  standard reads from t+426, and matching records from t forever.
  `Certified.sparse` uses just 112 prescribed bits of that panel when
  both spans are ≥ 47. The time and span guards apply to both theorems.
* With the same large spans, `Certified.hundred` needs only 100
  probes for the physical conclusion and exact records from offset 47
  onward. `Certified.plain` adds 92 positive probes in a lead-in and
  needs only the initial enclosure. It gives translation from t+2811
  and standard reads from t+2820 in a 2858-tick observation window.
* `Certified.warmed`: without a time or span test, 2338 matching bits
  starting at phase 92 give standard reads from t+2300, and matching
  records from t forever. `short_iff`, `sparse_iff` and `no_guard`
  are equivalences after existentially quantifying the start.
* `Certified.guarded_one` allows one defect in a guarded 611-tick
  phase-14 comparison in phase-94 coordinates. `Certified.hamming`
  allows an arbitrary phase and uses no span guard. If the errors over
  n ticks number E and n ≥ min(312E+3018, 520E+2441), a standard tail
  starts before the end of the panel. See `hamming_iff` and `rates`
  for the converse and a necessary bound on every nonstandard orbit.

This does **not** assert that every initial board ever attains any
of the finite tests. It is not a decision procedure for a negative
answer in bounded time.

## Shorter terminal certificate

`RibbonPlans` shares the seven earlier advances but *reruns*
the positive last B plate with a different sink. The unfiltered
transfer assumes no short next A gap. Its only terminal parity
restriction follows from 57 steps of travel. On a successful
output either the 104-step portal is present or a short deterministic
path forces the record at t+426 or t+451. Consequently:

* `Certified.contiguous` uses only the first 452 record ticks, with the
  same 37-guard and exact continuation from t as the older 464 test.
* `Certified.compact` samples 96 positions including the two final dark
  tests with t≥4 and both spans at least 37. Its agreement starts at
  offset 47, translation at 417, standard reads at 426.
* `Certified.bare` tests 168 bits and requires only the initial ink
  enclosure. The 72 positive probes imply the span guard at t+1874.
  The final queried departure is t+2325. Translation starts at t+2291
  and standard reads at t+2300. The theorem `Certified.bare_iff` is
  existential over all starting ticks. A rejected window gives no
  permanent negative answer.

## Numerical certificate

The generator is untrusted and uses only the Python standard library.
It emits a checked transfer for each of two relative orientations.
The positive branch has eight arcs, ending in the phase-95 stencil;
the negative branch reaches an empty deck after five arcs. The
successive inter-arc deck sizes (active lanes, including the initial
deck and the vacuous negative result but excluding the terminal sink) are
9 → 968 → 31140 → 1540 → 201 → 12 → 235 → 127 and
9 → 1446 → 19822 → 214 → 61 → 0. All candidate projections,
hash indexes, masks, search cuts and completed children are rechecked
by ordinary Lean kernel reduction. In particular the number of
candidate states is not presumed to be the number of real histories.

Run `./check.sh --sources` for regeneration and hash comparison
**only**. For the full proof use `./check.sh "$paths"` with Lean
4.36.0 and absolute colon-separated import paths including
`RibbonMemo`, `RibbonHundred`, `RibbonRawPlan`, `RibbonRawBare` and
their dependencies, but no generated ribbon modules. The script checks all generated hashes, strictly
compiles every module serially in a fresh directory, and compares
the axiom logs for the final certificates and physical wrappers. The final import test also combines both sets of entry points.
Allow substantial time for the finite search proofs.
