import NotchSquareTest

/-! # Soundness of the saturated-end test -/
namespace LangtonsAnt.LowBlack.Square
open Caps (table table_mem)

private theorem idx_inj {p q : Point} (hp : Inside p) (hq : Inside q)
    (he : idx p = idx q) : p = q := by
  simp [Inside,idx] at he hp hq <;> apply Prod.ext <;> omega

private def Matches (u : State) (m : Nat) :=
  ∀ p, Inside p → u.board p = m.testBit (idx p)

private theorem matches_step {u : State} {m : Nat} (hm : Matches u m) (hi : Inside u.pos) :
    Matches (step u) (m ^^^ 2^idx u.pos) := by
  intro p hp
  change flip u.board u.pos p = _
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases he : p = u.pos
  · subst p;simp [hm _ hi]
  · have hh : idx u.pos ≠ idx p := fun h => he (idx_inj hp hi h.symm)
    simp [flip_other _ he,hm p hp,hh]

private def Safe (u : State) :=
  ∃ m, Matches u m ∧ ∃ n, check (axisParity u) n m u.pos u.dir = true

private theorem outside {u : State} (hl : Legal u.pos) (ho : ¬ Inside u.pos) :
    Safe u ↔ ∃ m ∈ masks (axisParity u), Matches u m := by
  constructor
  · rintro ⟨m,hm,n,hn⟩
    refine ⟨m,?_,hm⟩
    cases n <;> simpa [check,ho,hl,table_mem] using hn
  · rintro ⟨m,ha,hm⟩
    exact ⟨m,hm,0,by simp [check,hl,ho,ha,table_mem]⟩


private theorem entry {p q : Point} {d : Direction}
    (h : move p d = q) (hl : Legal p) (ho : ¬ Inside p) (hi : Inside q) :
    (q,d) ∈ entries := by
  have hh : (q.1 = 0 ∧ d = .east) ∨ (q.2 = 0 ∧ d = .north) := by
    subst q
    cases d <;> simp [move,Legal,Inside] at hl ho hi ⊢ <;> omega
  unfold Inside at hi
  rcases hh with ⟨hx,rfl⟩ | ⟨hy,rfl⟩
  · apply List.mem_append.mpr
    refine .inl (List.mem_map.mpr ⟨q.2.toNat,List.mem_range.mpr (by omega),?_⟩)
    simp [Prod.ext_iff];omega
  · apply List.mem_append.mpr
    refine .inr (List.mem_map.mpr ⟨q.1.toNat,List.mem_range.mpr (by omega),?_⟩)
    simp [Prod.ext_iff];omega

private theorem passed {v : State} {m : Nat} (ha : m ∈ masks (axisParity v)) :
    tests (axisParity v) m = true := by
  exact List.all_eq_true.mp (certified (axisParity v) (by unfold axisParity;omega)) m ha

private theorem from_outside {p : Point} {v : State} {m : Nat} (h : move p v.dir = v.pos)
    (hl : Legal p) (ho : ¬ Inside p) (hi : Inside v.pos)
    (ha : m ∈ masks (axisParity v)) (hm : Matches v m) : Safe v := by
  have ht := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (passed ha)).1 _ (entry h hl ho hi)
  refine ⟨m,hm,32,?_⟩
  rw [ite_eq_left (show axisParity ⟨blank.board,v.pos,v.dir⟩ = axisParity v from rfl)] at ht
  exact ht

private theorem step_safe {u : State} (h : Safe u) (hl : Legal u.pos) (hn : Legal (step u).pos) :
    Safe (step u) := by
  by_cases hi : Inside u.pos
  · obtain ⟨m,hm,t,ht⟩ := h
    cases t with
    | zero => simp [check,hi,hl] at ht
    | succ t =>
      refine ⟨_,matches_step hm hi,t,?_⟩
      rw [check,ite_eq_right (show ¬ ¬ Legal u.pos from fun he => he hl),
        ite_eq_left hi,← hm _ hi] at ht
      rw [axisParity_step];exact ht
  · obtain ⟨m,ha,hm⟩ := (outside hl hi).mp h
    have hv : m ∈ masks (axisParity (step u)) := by rw [axisParity_step];exact ha
    have hx : Matches (step u) m := by
      intro p hp
      change flip u.board u.pos p = _
      rw [flip_other _ (show p ≠ u.pos from fun he => hi (he ▸ hp)),hm _ hp]
    by_cases he : Inside (step u).pos
    · exact from_outside rfl hl hi he hv hx
    · exact (outside hn he).mpr ⟨m,hv,hx⟩


private theorem grid_mem (p : Point) : p ∈ grid ↔ Inside p := by
  constructor
  · intro hp
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hx hy
    simp only [Inside];omega
  · intro hp
    unfold Inside at hp
    refine List.mem_flatMap.mpr ⟨p.2.toNat,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨p.1.toNat,List.mem_range.mpr (by omega),?_⟩⟩
    apply Prod.ext <;> simp only <;> omega

private theorem cells_mem {m : Nat} {u : State} (hm : Matches u m) (p : Point) :
    p ∈ cells m ↔ Inside p ∧ u.board p = true := by
  rw [cells,List.mem_filter,grid_mem]
  exact and_congr_right fun hp => by rw [hm _ hp]

theorem cap_three (s : State) (n : Nat)
    (hs : ¬ Inside s.pos) (ht : ¬ Inside (run s n).pos)
    (hi : ∀ p, Inside p → s.board p = false)
    (hl : ∀ i ≤ n, Legal (run s i).pos)
    (hg : ∀ p, Inside p → p.1 = 0 → (run s n).board p = false)
    (he : ∃ p, Inside p ∧ p.2 = 3 ∧ (run s n).board p = true) :
    (∃ xs : List Point, xs.Nodup ∧ 3 ≤ xs.length ∧
      ∀ p ∈ xs, Inside p ∧ (run s n).board p = true) ∨
      ((run s n).board (1,3) = true ∧ (run s n).board (1,1) = true) := by
  have h (i : Nat) (hii : i ≤ n) : Safe (run s i) := by
    induction i with
    | zero =>
      apply (outside (hl 0 (by omega)) hs).mpr
      refine ⟨0,seed _,?_⟩
      intro q hq
      rw [run_zero,hi _ hq]
      exact (Nat.testBit_lt_two_pow (Nat.pow_pos (by decide))).symm
    | succ i ih => exact step_safe (ih (by omega)) (hl _ (by omega)) (hl _ hii)
  obtain ⟨m,ha,hm⟩ := (outside (hl n (Nat.le_refl _)) ht).mp (h n (Nat.le_refl _))
  have hc := ((Bool.and_eq_true _ _).mp (passed ha)).2
  obtain ⟨p,hp,he,hb⟩ := he
  have hg' : (cells m).any (fun q => decide (q.1 = 0)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨q,hq,hgq⟩ := List.any_eq_true.mp hh
    obtain ⟨hqi,hqb⟩ := (cells_mem hm q).mp hq
    rw [hg q hqi (of_decide_eq_true hgq)] at hqb;contradiction
  have he' : (cells m).any (fun q => decide (q.2 = 3)) = true :=
    List.any_eq_true.mpr ⟨p,(cells_mem hm p).mpr ⟨hp,hb⟩,decide_eq_true he⟩
  simp only [hg',he',Bool.not_true,Bool.false_or] at hc
  rw [Bool.or_eq_true] at hc
  rcases hc with hh | hh
  · exact Or.inl ⟨cells m,List.filter_sublist.nodup (show grid.Nodup by decide),
      of_decide_eq_true hh,fun q hq => (cells_mem hm q).mp hq⟩
  · rw [Bool.and_eq_true] at hh
    right
    rw [hm (1,3) (by decide),hm (1,1) (by decide)]
    exact hh

end LangtonsAnt.LowBlack.Square
