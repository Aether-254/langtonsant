# The 36-read windows are controlled by one branch bit

Import `EntryThirtyOne`; namespace `LangtonsAnt.FinitePassage.Span`.
Run `bash check.sh "$LEAN_PATH"` on Lean 4.36.0 with an absolute
search path that includes `EntryTwentyFour` and its dependencies.

A prescribed forward word constrains the pre-entry board by its first
read at every visited cell. Rewinding through just those fixed cells
certifies several predecessors. In particular, the gap-14 experiment
RRLRRLRRLRRLLR, though locally realizable, cannot start on an actual
new record: the head would already be in the fresh half-plane three
ticks earlier.

Under `PulseFrom s a b c d U` and `InkRectangle s a b c d`,
`PulseFrom.one_bit` determines two read windows in each block k≥4:

* At relative tick 35, the next 17 reads are fixed.
* At tick 94, the read at that tick alone selects all 19 reads starting
  there (including the first nine ticks of the following block).
  The white branch agrees with the standard word on that window; the
  black alternative differs in five places. Neither assertion implies
  the black alternative can recur.

`PulseFrom.thirty_one` proves agreement with `standardColor` on the
31 common phases in each block k≥5: 0, 2–8, 35–51, 95–96, 98, 100–102.
The remaining phases and the converse to the full highway implication
have not been settled by this test.
