import ElevenWord
import ElevenTables

namespace LangtonsAnt.Oblique.Eleven
variable {s : State} {m y X L : Int} {P T N : Nat} {w : Nat → Bool}

theorem checked : Checked := certified

theorem twelve (q : Bool)
    (hs : ∀ t, L ≤ rank q (run s t).pos ∧ rank q (run s t).pos ≤ L+32)
    (h0 : s.pos.1 < X) (hw : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (he : ∀ t, N ≤ t → X ≤ (run s t).pos.1) : 12 ≤ entries X s N :=
  checked.twelve hs h0 hw he

theorem clock
    (h : HighwayFrom s T P (m,y)) (hf : FiniteSupport s.board) (hp : 0 < P)
    (hm : 0 < m) (q : Bool) (B : Int)
    (hs : ∀ t, T ≤ t → B ≤ tilt q (run s t).pos ∧ tilt q (run s t).pos ≤ B+32) :
    46*m ≤ P :=
  checked.clock h hf hp hm q B hs

theorem word_clock (hc : ConsistentWord P w)
    (q : Bool) (hm : 0 < (wordDrift P w).1) (hv : tilt q (wordDrift P w) = 0)
    (B : Int) (hs : ∀ i, i < P →
      B ≤ tilt q (wordPos w i) ∧ tilt q (wordPos w i) ≤ B+32) :
    46*(wordDrift P w).1 ≤ P :=
  checked.word_clock hc q hm hv B hs

theorem word_no_short (hc : ConsistentWord P w)
    (q : Bool) (hd : wordDrift P w = if q then (3,-1) else (3,1))
    (hu : P ≤ 137) (B : Int) (hs : ∀ i, i < P →
      B ≤ tilt q (wordPos w i) ∧ tilt q (wordPos w i) ≤ B+32) : False :=
  checked.word_no_short hc q hd hu B hs

end LangtonsAnt.Oblique.Eleven
