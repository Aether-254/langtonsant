import VentReduction
import VentEvidence

/-!
No table hypothesis remains in the public statements. All widths are
differences of linear levels, not counts of integer levels.
-/
namespace LangtonsAnt.Oblique
open Tilt

variable {a b W T H P : Nat} {s : State} {L : Int} {w : Nat → Bool}

theorem Tube.vent_price (h : Tube s T a b L W) (ha : 0<a) (hb : 0<b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    16*min a b + 2*delta a b ≤ W + Nat.gcd (2*min a b) (delta a b) :=
  Vent.checked.bounds h ha hb hn hf

theorem Tube.vent_gap (h : Tube s T a b L W) (ha : 0<a) (hb : 0<b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    16*min a b + delta a b ≤ W :=
  (Vent.checked.bounds h ha hb hn hf).gap hn

theorem Tube.vent_strict (h : Tube s T a b L W) (ha : 0<a) (hb : 0<b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : 16*min a b < W :=
  (Vent.checked.bounds h ha hb hn hf).strict hn

theorem Tube.vent_away (h : Tube s T a b L W) (ha : 0<a) (hb : 0<b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hd : ¬delta a b ∣ 2*min a b) :
    32*min a b + 3*delta a b ≤ 2*W :=
  (Vent.checked.bounds h ha hb hn hf).away hn hd

theorem Tube.vent_equality (h : Tube s T a b L W) (ha : 0<a) (hb : 0<b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : W ≤ 16*min a b + delta a b) :
    W = 16*min a b + delta a b ∧ delta a b ∣ 2*min a b :=
  (Vent.checked.bounds h ha hb hn hf).equality hn hw

theorem Tube.collapse_sixteen (h : Tube s T a b L W) (ha : 0<a) (hb : 0<b)
    (hf : FiniteSupport s.board) (hw : W ≤ 16*min a b) :
    a=b ∧ ∀ j, T ≤ j → L/a ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ L/a + 16 :=
  Vent.checked.collapse h ha hb hf hw

theorem Test.classify_vent (ha : 0<a) (hb : 0<b) (hn : a ≠ b)
    (hw : W + Nat.gcd (2*min a b) (Tilt.delta a b) < 16*min a b + 2*Tilt.delta a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true :=
  Vent.checked.classify ha hb hn hw

theorem Test.classify_sixteen (ha : 0<a) (hb : 0<b) (hn : a ≠ b)
    (hw : W ≤ 16*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  have := Nat.gcd_le_right (2*min a b) (show 0 < Tilt.delta a b by unfold Tilt.delta;omega)
  exact Test.classify_vent ha hb hn (by unfold Tilt.delta at *;omega)

theorem Test.anyUnequal_sixteen (hh : H ≤ 16) : Test.anyUnequal H = false :=
  Vent.checked.noUnequal hh

theorem Test.unequalWords_sixteen (hh : H ≤ 16) : Test.unequalWords H = [] :=
  Vent.checked.words hh

theorem Test.checked_above_sixteen :
    HighwayConjecture ↔ Test.chordCapture ∧ (∀ H, 16 < H → Test.anyUnequal H = false) ∧
      (∀ W, Test.diagonalCheck W = true) :=
  Vent.checked.reduction

theorem consistent_vent_price
    (ha : 0<a) (hb : 0<b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → L ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ L + W) :
    16*min a b + 2*delta a b ≤ W + Nat.gcd (2*min a b) (delta a b) :=
  Vent.checked.consistent ha hb hn hc hv hs

end LangtonsAnt.Oblique
