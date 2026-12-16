import VentCertified
import EdgeCertified

namespace LangtonsAnt.Oblique
open Tilt
variable {a b W T P : Nat} {s : State} {L : Int} {w : Nat → Bool}

theorem Tube.vent_uniform (h : Tube s T a b L W) (ha : 0<a) (hb : 0<b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    2*min a b ≤ (Flow.limit+18)*(W-16*min a b) :=
  (Flow.price Flow.checked h ha hb hn hf).uniform hn (h.vent_gap ha hb hn hf)

theorem Tube.vent_dyadic (h : Tube s T a b L W) (ha : 0<a) (hb : 0<b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    min a b < 2^264*(W-16*min a b) :=
  (Flow.price Flow.checked h ha hb hn hf).dyadic hn (h.vent_gap ha hb hn hf)

theorem Test.classify_uniform (ha : 0<a) (hb : 0<b) (hn : a ≠ b)
    (hw : (Flow.limit+18)*(W-16*min a b) < 2*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,L,h⟩
  exact ((Nat.not_le.mpr hw) (h.vent_uniform ha hb hn hf)).elim

theorem consistent_vent_uniform
    (ha : 0<a) (hb : 0<b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → L ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ L + W) :
    2*min a b ≤ (Flow.limit+18)*(W-16*min a b) :=
  (tube_of_linear_word hc hv hs).vent_uniform ha hb hn (wordRealization_finite P w)

theorem consistent_vent_dyadic
    (ha : 0<a) (hb : 0<b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → L ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ L + W) :
    min a b < 2^264*(W-16*min a b) :=
  (tube_of_linear_word hc hv hs).vent_dyadic ha hb hn (wordRealization_finite P w)

#print axioms Tube.vent_uniform
#print axioms Tube.vent_dyadic
#print axioms Test.classify_uniform
#print axioms consistent_vent_uniform
#print axioms consistent_vent_dyadic
end LangtonsAnt.Oblique
