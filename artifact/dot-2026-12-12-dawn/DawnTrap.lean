import DawnFlight

/-!
# No short period with a three-column component

If every launch passes the checker, every launch returns west. Every
such return preserves the cumulative traffic certificates of the
passive components. Iterating would force a twelfth east entry, which
the selected cut cannot support.
-/

namespace LangtonsAnt.FreshPieces.Dawn
open EastExcursionReplay
open Tenth (count counts_mono)

variable {s : State} {X y : Int} {P t n : Nat}

def Certificate : Prop := Passes 134 1 0 0 0 0 0 0 (0,0) .east

private theorem collect (ready : Certificate) (h : Data s P X y)
    (hw : (run s t).pos.1<X)
    (hp : Packed X (axisParity s) n (count s t (X+1)) (count s t (X+2))
      (count s t (X+3)) (run s t).board)
    (hcnt : n ≤ count s t X) : False := by
  generalize hlen : 11-n=k
  induction k generalizing n t with
  | zero =>
    have := reserved_entry h.orbit h.pos h.far (Nat.le_refl _) hw
    have := h.small
    unfold events at *
    unfold count at hcnt
    omega
  | succ k ih =>
    obtain ⟨N,hN,hN'⟩ := three_farther h.orbit h.pos X t
    obtain ⟨e,he,_,hc,hb⟩ := entry hN' hN hw
    have hp' : Packed X (axisParity s) n (count s (e+1) (X+1))
        (count s (e+1) (X+2)) (count s (e+1) (X+3)) (run s (e+1)).board := by
      obtain ⟨r₁,r₂,r₃,W,h₁,h₂,h₃,ha,ha'⟩ := hp
      have := counts_mono s (X+1) (t:=t) (N:=e+1) (by omega)
      have := counts_mono s (X+2) (t:=t) (N:=e+1) (by omega)
      have := counts_mono s (X+3) (t:=t) (N:=e+1) (by omega)
      exact ⟨r₁,r₂,r₃,W,by omega,by omega,by omega,ha,fun r hr => by rw [←hb r hr]; exact ha' r hr⟩
    have htick : n+1 ≤ count s (e+1) X :=
      Nat.le_trans (Nat.add_le_add_right hcnt 1) (tick hc he)
    obtain ⟨j,hj,_,hjx,hjp⟩ := launch ready h hc hp' htick
    exact ih hjx hjp (Nat.le_trans htick (counts_mono _ _ hj)) (by omega)

theorem impossible (ready : Certificate) (h : Data s P X y) : False := by
  have hx : s.pos.1<X := by have := h.far; omega
  refine collect (t:=0) (n:=0) ready h hx ?_ (Nat.zero_le _)
  exact ⟨0,0,0,_,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,.nil,
    fun r hr => by simp [h.white r hr]⟩

theorem three_lower (ready : Certificate) (h : HighwayFrom s 0 P (3,y))
    (hf : FiniteSupport s.board) : 138 ≤ P := by
  have hmass := four_mul_phase_mass h 0
  by_cases hp : P≤134
  · obtain ⟨_,h'⟩ := choose_cut h hp hf
    exact (impossible ready h').elim
  omega

theorem rotated_lower (ready : Certificate) {T : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board)
    (hv : v.1.natAbs=3 ∨ v.2.natAbs=3) : 138≤P := by
  have hh : HighwayFrom (run s T) 0 P v := by
    intro i _
    simpa only [← run_add, Nat.add_assoc] using h (T+i) (by omega)
  have hf' := finiteSupport_run s hf T
  have hr (r : Direction) (he : (rotatePoint r v).1=3) : 138≤P := by
    have heq : rotatePoint r v=(3,(rotatePoint r v).2) := Prod.ext he rfl
    have hh' := hh.rotate r
    rw [heq] at hh'
    exact three_lower ready hh' (finiteSupport_rotate hf' r)
  rcases (show v.1=3 ∨ v.1= -3 ∨ v.2=3 ∨ v.2= -3 by omega) with ha|ha|ha|ha
  · exact hr .north ha
  · exact hr .south (by simp only [rotatePoint];omega)
  · exact hr .east ha
  · exact hr .west (by simp only [rotatePoint];omega)

theorem short_linf (ready : Certificate) {T : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hP : P<138) :
    max v.1.natAbs v.2.natAbs≤2 := by
  have hs := h.forty_two_mul_linf hf
  by_cases he : v.1.natAbs=3 ∨ v.2.natAbs=3
  · have := rotated_lower ready h hf he
    omega
  omega

#print axioms impossible
#print axioms three_lower
#print axioms rotated_lower
#print axioms short_linf

end LangtonsAnt.FreshPieces.Dawn
