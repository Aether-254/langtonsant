import SignDeltaEnd

/-!
# Local update and the last query of the present site

Two neighboring finite deadlines suffice. Equality of deadlines
is a separate case: the variation statements do not infer a
turn from a flat transition.
-/

namespace LangtonsAnt.SignTrace.Delta

def Same (s : State) (t i : Nat) := (run s i).pos=(run s t).pos

def Final (s : State) (t j : Nat) :=
  t≤j ∧ Same s t j ∧ ∀ k, j<k → ¬Same s t k

variable {s : State} {t i D E j : Nat}

theorem flip_at (h : Same s t i) :
    atSite s (t+1) i= !readColor s t ∧ atSite s t i=readColor s t := by
  unfold Same at h
  simp [atSite,readColor,step,h]

theorem difference_iff : atSite s (t+1) i≠atSite s t i ↔ Same s t i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h (flip_other _ hn)
  intro hh
  rw [(flip_at hh).1,(flip_at hh).2]
  cases readColor s t <;> decide

theorem unique_final (hi : Final s t i) (hj : Final s t j) : i=j := by
  have he : ¬i<j := fun h => hi.2.2 j h hj.2.1
  have hf : ¬j<i := fun h => hj.2.2 i h hi.2.1
  omega

theorem stops (h : EndAt s t D) (g : EndAt s (t+1) E) (hi : max D E≤i) :
    ¬Same s t i := by
  rw [←difference_iff,g.clear _ (by omega),h.clear _ (by omega)]
  simp

theorem rise (h : EndAt s t D) (g : EndAt s (t+1) E) (he : D<E) :
    readColor s t=false ∧ Final s t (E-1) := by
  have hl := g.lo
  have hh : Same s t (E-1) := by
    by_cases ht : t+1=E
    · rw [show E-1=t by omega]
      rfl
    rw [←difference_iff,h.clear _ (by omega),g.last (by omega)]
    decide
  have hw := (flip_at hh).2.symm.trans (h.clear _ (by omega))
  exact ⟨hw,by omega,hh,fun _ hk => stops h g (by omega)⟩

theorem drop (h : EndAt s t D) (g : EndAt s (t+1) E) (he : E<D) :
    readColor s t=true ∧ Final s t (D-1) := by
  have hl := g.lo
  have hh : Same s t (D-1) := by
    rw [←difference_iff,g.clear _ (by omega),h.last (by omega)]
    decide
  have hb := (flip_at hh).2.symm.trans (h.last (by omega))
  exact ⟨hb,by omega,hh,fun _ hk => stops h g (by omega)⟩

theorem nonflat (h : EndAt s t D) (g : EndAt s (t+1) E) (hne : D≠E) :
    readColor s t=decide (E<D) ∧ Final s t (max D E-1) := by
  by_cases he : D<E
  · rw [decide_eq_false (by omega : ¬E<D),Nat.max_eq_right (by omega : D≤E)]
    exact rise h g he
  have hl : E<D := by omega
  rw [decide_eq_true hl,Nat.max_eq_left (by omega : E≤D)]
  exact drop h g hl

end LangtonsAnt.SignTrace.Delta
