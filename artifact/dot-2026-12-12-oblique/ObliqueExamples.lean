import ObliqueChords

/-! Primitive normal bounds and explicit oblique examples. -/

namespace LangtonsAnt.Oblique

theorem travel (s : State) (N : Nat) :
    ((run s N).pos.1 - s.pos.1).natAbs + ((run s N).pos.2 - s.pos.2).natAbs ≤ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hm : (run s (N+1)).pos = move (run s N).pos (run s (N+1)).dir := rfl
    rw [hm]
    cases (run s (N+1)).dir <;> simp only [move] <;> omega

theorem drift_distance {s : State} {t P : Nat} {m n : Int}
    (hh : HighwayFrom s t P (m,n)) : m.natAbs + n.natAbs ≤ P := by
  have h := travel (run s t) P
  rw [← run_add, (hh t (by omega)).1] at h
  dsimp only at h
  omega

theorem tangent_dvd {a b : Nat} {m n : Int} (hc : Nat.Coprime a b)
    (hz : linear a b (m,n) = 0) : b ∣ m.natAbs ∧ a ∣ n.natAbs := by
  change (a:Int)*m+(b:Int)*n=0 at hz
  have he := congrArg Int.natAbs (Int.neg_eq_of_add_eq_zero hz)
  rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
    Int.natAbs_natCast] at he
  exact ⟨hc.symm.dvd_of_dvd_mul_left (by rw [he]; exact Nat.dvd_mul_right _ _),
    hc.dvd_of_dvd_mul_left (by rw [← he]; exact Nat.dvd_mul_right _ _)⟩

/-- Bounded normalized width permits only finitely many reduced
positive integral normals, independently of the initial state. -/
theorem Tube.primitive {s : State} {a b T W : Nat} {B : Int}
    (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hc : Nat.Coprime a b) :
    b ≤ driftCap 0 (W / stepSize a b) ∧ a+b ≤ periodCap 0 (W / stepSize a b) := by
  have hk := scale_positive ha hb
  have hs : Cone (run s T) 0 (W / stepSize a b) :=
    h.cone hk (by rw [Nat.mul_one]; exact Nat.min_le_left _ _) (Nat.min_le_right _ _)
  obtain ⟨t,P,m,n,_,ho,hd,hp,hh,_⟩ := effective_tail hs hf
  obtain ⟨hm,hn⟩ := tangent_dvd hc (h.tangent hh)
  unfold Opposite at ho
  have hl := Nat.le_of_dvd (by omega : 0 < m.natAbs) hm
  have hu := Nat.le_of_dvd (by omega : 0 < n.natAbs) hn
  have hv := drift_distance hh
  exact ⟨Nat.le_trans hl hd, Nat.le_trans (by omega : a+b ≤ P)
    (Nat.le_trans hp (Nat.mul_le_mul_right _ hd))⟩

/-- The numerical entries are upper bounds, not realizability claims. -/
theorem examples :
    (slots 1 13, entryCap 1 13, columnCap 1 13) = (6, 1302, 4878) ∧
    (slots 1 15, entryCap 1 15, columnCap 1 15) = (7, 2853, 13356) ∧
    (slots 2 20, entryCap 2 20, columnCap 2 20) = (9, 7779, 52683) ∧
    (slots 0 10, entryCap 0 10, columnCap 0 10) = (5, 1563, 6813) ∧
    (slots 0 9, entryCap 0 9, columnCap 0 9) = (5, 1359, 2718) ∧
    (slots 0 8, entryCap 0 8, columnCap 0 8) = (4, 540, 1695) ∧
    (slots 1 17, entryCap 1 17, columnCap 1 17) = (8, 9780, 36522) := by
  decide +kernel

theorem tube_two_one {s : State} {T : Nat} {B : Int} (h : Tube s T 2 1 B 13)
    (hf : FiniteSupport s.board) :
    ∃ t P : Nat, ∃ m : Int, 0 < P ∧ m ≠ 0 ∧ m.natAbs ≤ 6^1302 ∧
      P ≤ m.natAbs * 4878 ∧ HighwayFrom s t P (m,-2*m) ∧ readCycle s t P := by
  obtain ⟨t,P,m,n,hp,ho,hz,⟨hd,hc⟩,hh,hr⟩ := h.effective (by decide) (by decide) hf
  have he : n = -2*m := by
    simp [linear] at hz
    omega
  subst n
  have h₀ : skip 2 1 = 1 := by decide
  have h₁ : 13 / stepSize 2 1 = 13 := by decide
  rw [h₀,h₁,driftCap,show slots 1 13 = 6 by decide,
    show entryCap 1 13 = 1302 by decide +kernel] at hd
  rw [h₀,h₁,show columnCap 1 13 = 4878 by decide +kernel] at hc
  exact ⟨t,P,m,hp,by unfold Opposite at ho; omega,hd,hc,hh,hr⟩

end LangtonsAnt.Oblique
