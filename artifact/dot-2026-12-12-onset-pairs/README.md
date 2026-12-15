# Exactly which first-onset pairs occur?

For an eventually standard orbit, let T be the earliest start of
*any positive* translating pose period, with arbitrary drift. Let U
be the earliest start of the project's fixed standard read phase
(`StandardHighwayFrom`), also allowing any drift. In namespace
`LangtonsAnt.Onset`, the corresponding predicates are `Physical`
and `Canonical`; these times need not agree.

**Complete spectrum (`classification`).** A finite-support initial
board with that pair exists if and only if T ≤ U < T+104 and either

* T=0 (so all 104 initial phases are possible), or
* U−T belongs to the following **22** offsets:

```
2, 7, 23, 24, 25, 26, 27, 28, 29, 30, 33,
34, 35, 36, 37, 44, 55, 96, 97, 101, 102, 103
```

Every listed offset occurs at **every prescribed positive T**, not
just once. Necessity does not assume finite support. This classifies
possible onset times once a standard future exists; it does not assert
that every start has one.

**Sharp rewind (`rewind_two`, `universal_iff`).** From *any*
`StandardHighwayFrom s U v`, not necessarily at the least possible U,
one immediately gets `HighwayFrom s (U-2) 104 v` with natural subtraction.
No larger uniform rewind is valid, even when restricted to finite starts.

## The obstruction and the witness

1. `cancel_tail` shifts both ends of a later period far enough along the
   earlier one and cancels the common translation. Hence the standard
   104-step pose law already holds at T.
2. If T>0, the incoming edge forces the preceding **position** to agree
   across the translation. If that point is ever queried again, the
   shifted boards agree there and synchronized flips propagate equality
   back to T−1. That would force the preceding direction too, contradicting
   minimality. `last_actual` and `last_copy` are general results for
   arbitrary first physical periods.
3. Consequently guide phase i=T+103−U must be a last visit. Conversely,
   at any such phase flip that one bit and reverse the heading. The two
   changes cancel in the first turn; the differing bit is never read
   again. Rewind T−1 steps to obtain a finite start. The deliberate
   heading error rules out an earlier pose law at **any** period. The
   primitive standard read period rules out an earlier canonical phase.
4. `OnsetTable` checks the 104 coordinates directly against the release
   ant. Across one block x ranges from −4 to 2 and each block translates
   by (−2,−2), so only copies 0 through 3 can return to an original point.
   The finite last-visit test includes explicit forward return witnesses
   for the other 82 phases. Nothing relies on an unproved numerical scan.

## Replay

Run `bash check.sh` with Lean 4.36.0 on PATH. The only release entry
point is `DelayedHighway`. A fresh temporary build checks the new
modules, all table certificates, and the complete theorem audit.
