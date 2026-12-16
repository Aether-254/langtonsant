import SignDeltaTurn

/-!
# Exact variation tests, including the two endpoints

"Present or later" includes t itself. On a strict increase from
D=t the final visit may be t, not a strictly later return.
-/

namespace LangtonsAnt.SignTrace.Delta

variable {s : State} {t D E : Nat}

theorem up_iff (h : EndAt s t D) (g : EndAt s (t+1) E) :
    D<E ↔ ∃ j, D≤j ∧ Same s t j := by
  constructor
  · intro he
    exact ⟨E-1,by omega,(rise h g he).2.2.1⟩
  rintro ⟨j,hj,hs⟩
  exact Nat.lt_of_not_le fun hx => stops h g (by omega) hs

theorem down_iff (h : EndAt s t D) (g : EndAt s (t+1) E) :
    E<D ↔ ∃ j, E≤j ∧ Same s t j := by
  constructor
  · intro he
    exact ⟨D-1,by omega,(drop h g he).2.2.1⟩
  rintro ⟨j,hj,hs⟩
  exact Nat.lt_of_not_le fun hx => stops h g (by omega) hs

theorem flat_iff (h : EndAt s t D) (g : EndAt s (t+1) E) :
    D=E ↔ ∀ j, min D E≤j → ¬Same s t j := by
  constructor
  · intro he j hj
    exact stops h g (by omega)
  intro hh
  have hup : ¬D<E := fun hde => by
    obtain ⟨j,hj,hs⟩ := (up_iff h g).mp hde
    exact hh j (by omega) hs
  have hdn : ¬E<D := fun hed => by
    obtain ⟨j,hj,hs⟩ := (down_iff h g).mp hed
    exact hh j (by omega) hs
  omega

theorem residue (h : EndAt s t D) (g : EndAt s (t+1) E) (hne : D≠E) :
    (max D E-(t+1))%4=0 := by
  have he := (nonflat h g hne).2
  have ht := he.1
  have hh := Wall.clock (s:=s) (a:=max D E-1) (b:=t) he.2.1
  have hl := g.lo
  omega

theorem separated (h : EndAt s t D) (g : EndAt s (t+1) E) (hne : D≠E) :
    (D=t ∧ E=t+1 ∧ Final s t t) ∨ t+5≤max D E := by
  have ht := h.lo
  have hl := g.lo
  have hm := residue h g hne
  by_cases hx : t+5≤max D E
  · exact Or.inr hx
  have he : max D E-1=t := by omega
  exact Or.inl ⟨by omega,by omega,he ▸ (nonflat h g hne).2⟩

theorem empty_step (h : EndAt s t t) (g : EndAt s (t+1) E) :
    E=t+1 ↔ Final s t t := by
  have hh := (rise h g (Nat.lt_of_succ_le g.lo)).2
  have ht := g.lo
  constructor
  · intro he
    rwa [show E-1=t by omega] at hh
  intro he
  have := unique_final hh he
  omega

theorem single (h : EndAt s t (t+1)) (g : EndAt s (t+1) E) :
    E=t+1 ∧ readColor s t=true ∧ Final s t t := by
  have ht := g.lo
  have hb : readColor s t=true := by
    have he := h.last (by omega)
    rw [show t+1-1=t by omega] at he
    exact he
  have he : E=t+1 := by
    by_cases hu : t+1<E
    · rw [(rise h g hu).1] at hb
      contradiction
    omega
  exact ⟨he,hb,Nat.le_refl _,rfl,fun _ hk => stops h g (by omega)⟩

end LangtonsAnt.SignTrace.Delta
