import SpanTwelveClosure
import PassageUpperSpeed

namespace LangtonsAnt.Subband.ProjectedControl
open WidthTen FinitePassage

def OrientedSpan (W : Nat) (s : State) : Prop :=
  ∃ r : Direction, ∃ B : Int, ∃ T : Nat, ∀ n, T≤n →
    B ≤ weight (run (rotateState r s) n).pos ∧ weight (run (rotateState r s) n).pos ≤ B+W

theorem standard_oriented_span {W : Nat} {s : State} (hW : 10≤W)
    (hs : EventuallyStandard s) : OrientedSpan W s := by
  obtain ⟨r,B,T,ht⟩ := standard_captured_ten hs
  exact ⟨r,B,T,fun i hi => by have := ht i hi; omega⟩

def SpanSound (W : Nat) : Prop :=
  ∀ {s : State}, FiniteSupport s.board → ∀ B : Int, ∀ T : Nat,
    (∀ n, T≤n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) →
      EventuallyStandard s

theorem SpanSound.oriented {W : Nat} (hW : SpanSound W) {s : State}
    (hf : FiniteSupport s.board) (hs : OrientedSpan W s) : EventuallyStandard s := by
  obtain ⟨r,B,T,ht⟩ := hs
  obtain ⟨U,v,hv,hh⟩ := hW (finiteSupport_rotate hf r) B T ht
  have h' := hh.rotate (inverseRotation r)
  rw [rotateState_inverse] at h'
  refine ⟨U,_,?_,h'⟩
  obtain ⟨x,y⟩ := v
  rcases hv with ⟨hx,hy⟩
  cases r <;> simp [DiagonalDrift,rotatePoint,inverseRotation] at hx hy ⊢ <;> omega

/-- Any fixed span classification weakens the remaining all-periodic
geometric obligation from other span certificates. -/
theorem highway_iff_upper_speed_and_span {W : Nat} (hW : 10≤W) (sound : SpanSound W) :
    HighwayConjecture ↔
      (∀ s : State, FiniteSupport s.board → PositiveUpperSpeed s) ∧
      (∀ s : State, FiniteSupport s.board → PeriodicTail s → OrientedSpan W s) := by
  constructor
  · intro h
    refine ⟨fun s hf => ?_,fun s hf _ => standard_oriented_span hW (h s hf)⟩
    obtain ⟨T,v,_,hh⟩ := h s hf
    exact periodic_positive ⟨T,104,v,by decide,hh.1⟩
  · rintro ⟨h₁,h₂⟩ s hf
    exact sound.oriented hf (h₂ s hf ((positive_iff_periodic hf).1 (h₁ s hf)))

#print axioms standard_oriented_span
#print axioms SpanSound.oriented
#print axioms highway_iff_upper_speed_and_span

end LangtonsAnt.Subband.ProjectedControl
