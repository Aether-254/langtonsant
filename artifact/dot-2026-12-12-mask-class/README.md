# Exact classification by ordered record masks

Entry point `import ClassBridge`, namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification`.
Replay with `bash check.sh PATH` where PATH supplies **GaugeWheel** and
**RibbonCertificate** and their dependencies. The latter is the checked
two-sided eight-arc certificate of the standard pulse converse.
The first six files, through `ClassCounter`, do not need that certificate.
No search instance is evaluated in this packet.

## A direct phase check

The reference `base` has length 104 with marks at **departure** offsets
4, 37, 47, 94, aligned to the certified standard read phase. A positive
mask is a literal ordered list of nonzero length, with cyclic repetition.
`Standard l` says its ordered primitive prefix `shrink l` equals
`reroot base j` for some j < 104. Equivalently l has positive length
divisible by 104 and is exactly the spelling from that phase to its end.
The 104 possible phases are distinguished: two marks 33 apart occur
only at 4 and 37. `scan l` uses a fixed-size probe to nominate one phase
and then compares one whole candidate spelling. It does not compute
the primitive root or enumerate a graph. `scan_exact` proves that
`some j` is returned precisely for that literal phase, for all inputs,
including invalid lengths, repeated spellings and the empty list.

* `late` characterizes every sufficiently late prescribed start A on a
  known standard highway from T: an exact nonempty mask suffix occurs
  there iff the scan gives (A−T) mod 104. The cutoff can depend on
  prehistory and the arbitrary observer rectangle, not on the tested
  list. `occurs` realizes every standard spelling on the blank trajectory.
* `physical` concerns an **infinite exact** record suffix `Pattern v T l`
  of nonzero mask length for a **legitimate** view: all initial ink is
  enclosed. The mask is standard iff the original trajectory eventually
  becomes a standard highway. In the positive direction `forced` gives
  the explicit aligned time T+(104−j)+29·104. This uses the actual
  checked eight-arc result, not just a relation on speed or drift. It
  neither claims this onset is optimal nor aligns arbitrary early reads
  at T. The scan alone on a finite prefix is **not** such a detector.

## Counterexamples and quantifiers

`counter l` skips standard spellings, then invokes the existing finite
`Run.stream` only if needed. `bad l` is its Boolean success flag.
`witness` proves that a returned (finite seed f, first-return index k)
translates from time zero with true least positive period
P = 2·half(|shrink l|)·k and with the same least read period. At
`stampAt (shrink l) k` its boxed observation repeats l with exactly the
given phase. The orbit is not eventually standard. No late start
can yield a shorter translating period.

`bad_iff` gives `bad l = true ↔ Occurs l ∧ ¬ Standard l`. With the
physical converse, `obstruction` is equivalent to existence of a
legitimate nonstandard trajectory carrying that exact mask. Indeed
`individual` tests every such realization, not only the returned seed.
`shrink_bad` preserves the verdict on taking the literal primitive prefix.

`masks` and `primitive_masks` prove
```
ConsistentWordsAreStandard
  ↔ ∀ l, Occurs l ↔ Standard l
  ↔ (in the separate theorem) ∀ l, Primitive l → bad l = false.
```
For clarity these are equivalences of the three whole statements.
`conjecture` separates the full highway conjecture into both:
(1) **Regular**, eventual repetition of untagged historical record bits
for every finite initial board and each fixed observer rectangle,
and (2) no primitive counterexample mask. The latter is a family of
finite tests, not a finite bound on all masks. No such universal
exclusion or recurrence theorem, and hence no general conjecture
proof, is claimed.
