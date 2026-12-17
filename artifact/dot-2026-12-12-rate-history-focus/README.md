# Sharp 100-bit decoding for the periodic observer-limit catalogue

Import `FocusDecode` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus`).
Replay with `bash check.sh PATH` supplying **WheelStandard** and
dependencies. All marker comparisons are symbolic; no simulation or
enumerative replay is required.

Under the **promise** that the target is one of the 313 ordered
infinite periodic limit words of a standard trajectory, exactly
**100 consecutive bits** are necessary and sufficient in the worst
case (`sharp`, `window`, `standard_window`). The start offset t
within each candidate word is prescribed and known. A decoder does
not infer a phase relative to an unknown absolute origin.

* In a two-mark family the indices a,b in [0,104) have separation
  at least ten and b ≡ a+2 modulo four. At least one mark is visible
  in [0,100). If the partner is hidden, its residue determines it
  uniquely in the four places **100,101,102,103**. This also
  separates the two different projected families.
* The full family always has visible marks of both parities. At
  least one whole marker pair (4,94) or (37,47) survives rotation
  into the first 100 places; either determines the phase. Zero
  has no marks.
* At 99 bits, the even-slice phase 5 and odd-slice phase 52 have
  exactly the same sole mark at **89** among offsets 0 through 98.
  At 99 the former reads zero, the latter one (`collision`).
  Rotation invariance transports this sharp threshold to every
  known window offset.

`decode t xs` compares the supplied list with the 100-bit panels.
`decode_some` and `decode_none` specify it on arbitrary inputs;
wrong lengths and impossible panels return none. On a match the
output is the unique entire stream consistent with the catalogue.
The result does **not** certify the promise, test onset on an unknown
trajectory, or exclude other finite observer windows. In particular
this larger catalogue includes non-genuine periodic limits, unlike
the 104-phase standard-only synchronization problem.
