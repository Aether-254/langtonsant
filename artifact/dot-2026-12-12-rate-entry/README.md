# Read constraints from the untagged standard record rhythm

Import `EntryTwentyFour`; namespace `LangtonsAnt.FinitePassage.Span`.
Use Lean 4.36.0 and run `bash check.sh "$LEAN_PATH"` with an absolute
search path including `RecordShape` and its dependencies.

* `Entry.realized_iff` is an exact local result. Start at the origin
  facing east, with all x≥0 white and arbitrary ink to the west. The
  possible pairs (read list, signed height) up to the first x=1 arrival
  exactly n ticks later are precisely `Entry.table n`. Every entry has a
  finite-support realization. This does not require or certify a prior
  history, a repeated record pattern, or a highway.
* At n=10 there is one word, RRRLLLLRLR. At n=14 there are exactly four.
  One n=14 branch lands at height −3 and forces x=2 ten ticks later.
  The remaining three land at +1. All five force the next four reads
  RRRL. Here R denotes a white read and L a black read.
* `Entry.Pair.pattern` lifts the filter to consecutive records on one
  axis of the historical enclosure. It requires the initial ink covered
  in that axis, sufficient previous span, and no third record on that
  axis for ten ticks. Rotation, not reflection, preserves the signed
  displacement to the left of the arrival heading.
* Given only a valid initial ink enclosure and `PulseFrom s a b c d U`
  (the untagged historical record bit equals the standard pulse pattern
  from U), `PulseFrom.patterns` forces both short local patterns in each
  aligned block k≥4. In particular each transverse displacement is +1.
  `PulseFrom.twenty_four` proves agreement with `standardColor` at phases
  3–8, 38–51, 95–96, 101–102 in each aligned block k≥5.

This is a partial converse. The calculation does not settle the other
80 reads, or infer a standard highway from the signal alone.
