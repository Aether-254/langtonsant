import WindowOnline
import EnergyWindowVerified

namespace LangtonsAnt.WideWindow.Online
open Twelve.Certified.Energy17 (detector_span_twelve detector_span_thirteen captureAdvance)

private theorem first {P : Nat → Bool} (n : Nat) :
    (∃ i≤n, P i = true) → ∃ j≤n, P j = true ∧ ∀ i<j, P i = false := by
  induction n with
  | zero =>
    rintro ⟨i,hi,hP⟩
    have : i=0 := by omega
    subst i
    exact ⟨0,Nat.le_refl _,hP,fun i hi => (by omega : False).elim⟩
  | succ n ih =>
    intro h
    by_cases h' : ∃ i≤n, P i = true
    · obtain ⟨j,hj,hj',hmin⟩ := ih h'
      exact ⟨j,by omega,hj',hmin⟩
    · obtain ⟨i,hi,hP⟩ := h
      have hi' : i=n+1 := by
        by_cases h'' : i≤n
        · exact (h' ⟨i,h'',hP⟩).elim
        · omega
      subst i
      refine ⟨n+1,Nat.le_refl _,hP,?_⟩
      intro i hi
      cases hp : P i
      · rfl
      · exact (h' ⟨i,by omega,hp⟩).elim

theorem seek_twelve (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ fuel j, seek s 12 5 captureAdvance fuel = some j := by
  rw [detector_span_twelve]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨j,hj,hP,hmin⟩ := first (P := fast s 12 5 captureAdvance) n ⟨n,Nat.le_refl _,hn⟩
    exact ⟨n,j,(seek_exact _ _ _ _ _ _).2 ⟨hj,hP,hmin⟩⟩
  · rintro ⟨fuel,j,h⟩
    exact ⟨j,((seek_exact _ _ _ _ _ _).1 h).2.1⟩

theorem seek_thirteen (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ fuel j, seek s 13 6 (captureAdvance+1) fuel = some j := by
  rw [detector_span_thirteen]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨j,hj,hP,hmin⟩ := first (P := fast s 13 6 (captureAdvance+1)) n ⟨n,Nat.le_refl _,hn⟩
    exact ⟨n,j,(seek_exact _ _ _ _ _ _).2 ⟨hj,hP,hmin⟩⟩
  · rintro ⟨fuel,j,h⟩
    exact ⟨j,((seek_exact _ _ _ _ _ _).1 h).2.1⟩

theorem conjecture_iff_streaming :
    HighwayConjecture ↔ ∀ s : FiniteState, ∃ fuel j, seek s 13 6 (captureAdvance+1) fuel = some j := by
  rw [Twelve.Certified.Energy17.highway_iff_wide_window]
  constructor
  · intro h s
    exact (seek_thirteen s).1 ((detector_span_thirteen s).2 (h s))
  · intro h s
    exact (detector_span_thirteen s).1 ((seek_thirteen s).2 (h s))

#print axioms seek_twelve
#print axioms seek_thirteen
#print axioms conjecture_iff_streaming

end LangtonsAnt.WideWindow.Online
