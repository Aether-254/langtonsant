import TwelveAsymFast
import WindowHash

namespace LangtonsAnt.Twelve.Energy.Certified
open WideWindow

private theorem first_hit {P : Nat → Bool} (n : Nat) :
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

theorem hashed_seek_17_exact (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ fuel j, Online.Hashed.seek s 13 6 17 fuel = some j := by
  rw [fast_thirteen_17_exact]
  simp only [Online.Hashed.seek_eq]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨j,hj,hP,hmin⟩ := first_hit (P:=fast s 13 6 17) n ⟨n,Nat.le_refl _,hn⟩
    exact ⟨n,j,(Online.seek_exact _ _ _ _ _ _).2 ⟨hj,hP,hmin⟩⟩
  · rintro ⟨n,j,h⟩
    exact ⟨j,((Online.seek_exact _ _ _ _ _ _).1 h).2.1⟩

theorem conjecture_iff_hashed_17 :
    HighwayConjecture ↔ ∀ s : FiniteState, ∃ fuel j, Online.Hashed.seek s 13 6 17 fuel = some j := by
  rw [conjecture_iff_asymFast]
  constructor
  · intro h s
    exact (hashed_seek_17_exact s).1 ((asymFast_exact s).2 (h s))
  · intro h s
    exact (asymFast_exact s).1 ((hashed_seek_17_exact s).2 (h s))

#print axioms hashed_seek_17_exact
#print axioms conjecture_iff_hashed_17

end LangtonsAnt.Twelve.Energy.Certified
