# Shortest hairpin at strip separation nine

Use `LangtonsAnt.Bilateral.Hairpin.Plane`. Separation D is the
absolute difference of the lower transverse levels of the two
outward standard tails in a common absolute frame. Each strip has
eleven levels. The edge budget T measures the ordinary bridge from s
to `run s T`; the outward tails start at `reverseC s` and `run s T`.

* `small_total`: for any starting board, a bridge with T ≤ 4 must
  have D = 11. At T = 3 this follows from the short-bridge table.
  For T = 4, trim to the exact-clock core. Its two phases each
  come from the 22 critical delays. The kernel checks the three
  remaining turns against the original local comparison and three
  additional sites guaranteed untouched on the bridge.
* `five`, `five_core`: a finite seed witnesses T = 5, D = 9, with
  both least pose clocks equal to five. Its ordinary head returns
  to its initial site after four steps and then moves to (0,1).
  This is not a Manhattan-geodesic bridge. Reversal toggles the
  endpoint bit, as in the time-reversal involution.
* `nine_iff`: some finite-support seed has separation nine at
  edge budget T exactly when T ≥ 5. The witnesses for larger T
  here use padding; this does **not** assert both clocks are T.
* `gap_iff`: for every D ≥ 9, a finite witness exists exactly
  when D is odd, D ≤ T+7+(T mod 2), and D = 9 implies T ≥ 5.

The existence statements do not fix the two clocks jointly or
the absolute placement. No classification of D < 9 is asserted.
The enumeration is limited to the existing critical phase lists
and eight three-turn words, not arbitrary starting boards.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`HairpinGap` and dependencies. Both modules are rebuilt and
the 23 public theorem axiom reports compared exactly.
