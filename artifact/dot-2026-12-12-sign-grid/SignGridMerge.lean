import SignGridRoster

/-!
# Every possible failure of the reverse implication

A defect is a pair of different sites merged by the forward P-shift.
There is at most one defect with prescribed ordered phase residues.
-/

namespace LangtonsAnt.SignTrace.Grid

structure Defect (s : State) (T P i j : Nat) : Prop where
  left : T≤i
  right : T≤j
  before : (run s i).pos≠(run s j).pos
  after : (run s (i+P)).pos=(run s (j+P)).pos

variable {s : State} {T P i j k l : Nat}

theorem Defect.reverse (h : Defect s T P i j) : Defect s T P j i :=
  ⟨h.right,h.left,Ne.symm h.before,h.after.symm⟩

theorem Defect.hue (h : Defect s T P i j) : i%4=j%4 := by
  have := Wall.clock h.after
  omega

theorem Defect.off (h : Defect s T P i j) (hf : Forward s T P) : i%P≠j%P := by
  intro he
  have hh := injective hf (Nat.le_trans h.left (Nat.le_add_right _ P))
    (Nat.le_trans h.right (Nat.le_add_right _ P)) h.after (Nat.add_mod_eq_add_mod_right _ he)
  exact h.before (by rw [show i=j by omega])

theorem ordered (hf : Forward s T P) (h : Defect s T P i j) (g : Defect s T P k l)
    (hi : i%P=k%P) (hj : j%P=l%P) (hl : i≤k) : i=k ∧ j=l := by
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hi.symm)
  have ht := h.left
  have hu := h.right
  have hv := g.left
  have hw := g.right
  have he := push hf (by omega) (by omega) h.after hd
  rw [show i+P+(k-i)=k+P by omega,show j+P+(k-i)=j+(k-i)+P by omega,g.after] at he
  have hx : l%P=(j+(k-i))%P := by
    rw [Nat.add_mod j,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod,hj]
  have hy := injective hf (by omega) (by omega) he (Nat.add_mod_eq_add_mod_right _ hx)
  by_cases hm : i=k
  · omega
  have hb := Nat.le_of_dvd (by omega) hd
  have hz := push hf (by omega) (by omega) h.after (Nat.dvd_sub hd (Nat.dvd_refl _))
  rw [show i+P+(k-i-P)=k by omega,show j+P+(k-i-P)=l by omega] at hz
  exact (g.before hz).elim

theorem unique_defect (hf : Forward s T P) (h : Defect s T P i j) (g : Defect s T P k l)
    (hi : i%P=k%P) (hj : j%P=l%P) : i=k ∧ j=l := by
  by_cases hl : i≤k
  · exact ordered hf h g hi hj hl
  obtain ⟨rfl,rfl⟩ := ordered hf g h hi.symm hj.symm (by omega)
  exact ⟨rfl,rfl⟩

end LangtonsAnt.SignTrace.Grid
