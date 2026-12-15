import AxialPressureWidth
import AxialNineCertified
import Clock42Verified

namespace LangtonsAnt
open AxialRails.Search

variable (h14 : Stream.Closed (Stream.start true root 4 14))
variable (h21 : Stream.Closed (Stream.start false root 2 21))
include h14 h21

omit h14 h21 in
private theorem HighwayFrom.twoCell_of_axial_le_156 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤156)
    (hv : v.1=0 ∨ v.2=0) : TwoCellAxialDrift v := by
  obtain ⟨hpos,hdir⟩ := h T (Nat.le_refl _)
  have hpar := (axisParity_run s (T+P)).trans (axisParity_run s T).symm
  unfold axisParity weight at hpar
  rw [hpos,hdir] at hpar
  simp only at hpar
  have hs := h.forty_two_mul_linf hf
  have hz := h.drift_ne_zero hp
  have hn : v.1≠0 ∨ v.2≠0 := by
    by_cases hh : v.1=0
    · exact .inr (fun he => hz (Prod.ext hh he))
    · exact .inl hh
  unfold TwoCellAxialDrift
  omega

/-- At the first admissible axial period, the whole tail is trapped in
exactly ten rows, and hits both sides within its very first period. -/
theorem HighwayFrom.horizontal_height_at_156_of_caps {s : State} {T : Nat} {a : Int}
    (h : HighwayFrom s T 156 (a,0)) (hf : FiniteSupport s.board) :
    ∃ B : Int, (∀ n≥T, B ≤ (run s n).pos.2 ∧ (run s n).pos.2 ≤ B+9) ∧
      ∃ i j, i<156 ∧ j<156 ∧ (run s (T+i)).pos.2=B ∧ (run s (T+j)).pos.2=B+9 := by
  have ht := h.twoCell_of_axial_le_156 hf (by decide) (by decide) (.inr rfl)
  obtain ⟨i,j,hi,hj,hspread⟩ := AxialNine.Certified.horizontal_phase_spread hf (by decide) h
  let B := (run s (T+i)).pos.2
  have cost (x y : Nat) (hx : T≤x) (hy : T≤y) :
      ((run s y).pos.2-(run s x).pos.2).natAbs ≤ 9 := by
    have hc := AxialRails.periodic_tail_width_cost_of_caps h14 h21 hf (by decide) ht h hx hy
    simp only [ite_true] at hc
    omega
  have hreach : (run s (T+j)).pos.2=B+9 := by
    have := cost (T+i) (T+j) (by omega) (by omega)
    dsimp only [B]
    omega
  refine ⟨B,?_,i,j,hi,hj,rfl,hreach⟩
  intro n hn
  have hl := cost (T+j) n (by omega) hn
  have hu := cost (T+i) n (by omega) hn
  dsimp only [B] at *
  omega

#print axioms HighwayFrom.horizontal_height_at_156_of_caps

theorem HighwayFrom.vertical_width_at_156_of_caps {s : State} {T : Nat} {a : Int}
    (h : HighwayFrom s T 156 (0,a)) (hf : FiniteSupport s.board) :
    ∃ B : Int, (∀ n≥T, B ≤ (run s n).pos.1 ∧ (run s n).pos.1 ≤ B+9) ∧
      ∃ i j, i<156 ∧ j<156 ∧ (run s (T+i)).pos.1=B ∧ (run s (T+j)).pos.1=B+9 := by
  have hrot : HighwayFrom (rotateState .west s) T 156 (-a,0) := h.rotate .west
  obtain ⟨B,hB,i,j,hi,hj,he,hf'⟩ := hrot.horizontal_height_at_156_of_caps h14 h21
    (finiteSupport_rotate hf .west)
  have coord (n : Nat) : (run (rotateState .west s) n).pos.2 = (run s n).pos.1 := by
    rw [rotate_run]
    rfl
  exact ⟨B,fun n hn => by simpa only [coord] using hB n hn,
    i,j,hi,hj,by simpa only [coord] using he,by simpa only [coord] using hf'⟩

#print axioms HighwayFrom.vertical_width_at_156_of_caps

end LangtonsAnt
