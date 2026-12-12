import NotchCapTest

/-! # Soundness of the two strip-end checks -/
namespace LangtonsAnt.LowBlack.Caps
variable {b : Bool}

private theorem idx_inj {p q : Point} (hp : Inside b p) (hq : Inside b q)
    (he : idx b p = idx b q) : p = q := by
  cases b <;> simp [Inside,idx,width,height] at he hp hq <;> apply Prod.ext <;> omega

private def Matches (b : Bool) (u : State) (m : Nat) :=
  ∀ p, Inside b p → u.board p = m.testBit (idx b p)

private theorem matches_step {u : State} {m : Nat} (hm : Matches b u m) (hi : Inside b u.pos) :
    Matches b (step u) (m ^^^ 2^idx b u.pos) := by
  intro p hp
  change flip u.board u.pos p = _
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases he : p = u.pos
  · subst p;simp [hm _ hi]
  · have hh : idx b u.pos ≠ idx b p := fun h => he (idx_inj hp hi h.symm)
    simp [flip_other _ he,hm p hp,hh]

private def Safe (b : Bool) (u : State) :=
  ∃ m, Matches b u m ∧ ∃ n, check b (axisParity u) n m u.pos u.dir = true

private theorem outside {u : State} (hl : Legal b u.pos) (ho : ¬ Inside b u.pos) :
    Safe b u ↔ ∃ m ∈ masks b (axisParity u), Matches b u m := by
  constructor
  · rintro ⟨m,hm,n,hn⟩
    refine ⟨m,?_,hm⟩
    cases n <;> simpa [check,ho,hl,table_mem] using hn
  · rintro ⟨m,ha,hm⟩
    exact ⟨m,hm,0,by simp [check,hl,ho,ha,table_mem]⟩


private theorem entry {p q : Point} {d : Direction}
    (h : move p d = q) (hl : Legal b p) (ho : ¬ Inside b p) (hi : Inside b q) :
    (q,d) ∈ entries b := by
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

private theorem passed {v : State} {m : Nat} (ha : m ∈ masks b (axisParity v)) :
    tests b (axisParity v) m = true := by
  exact List.all_eq_true.mp (certified b (axisParity v) (by unfold axisParity;omega)) m ha

private theorem from_outside {p : Point} {v : State} {m : Nat} (h : move p v.dir = v.pos)
    (hl : Legal b p) (ho : ¬ Inside b p) (hi : Inside b v.pos)
    (ha : m ∈ masks b (axisParity v)) (hm : Matches b v m) : Safe b v := by
  have ht := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (passed ha)).1 _ (entry h hl ho hi)
  refine ⟨m,hm,30,?_⟩
  rw [ite_eq_left (show axisParity ⟨blank.board,v.pos,v.dir⟩ = axisParity v from rfl)] at ht
  exact ht

private theorem step_safe {u : State} (h : Safe b u) (hl : Legal b u.pos) (hn : Legal b (step u).pos) :
    Safe b (step u) := by
  by_cases hi : Inside b u.pos
  · obtain ⟨m,hm,t,ht⟩ := h
    cases t with
    | zero => simp [check,hi,hl] at ht
    | succ t =>
      refine ⟨_,matches_step hm hi,t,?_⟩
      rw [check,ite_eq_right (show ¬ ¬ Legal b u.pos from fun he => he hl),
        ite_eq_left hi,← hm _ hi] at ht
      rw [axisParity_step];exact ht
  · obtain ⟨m,ha,hm⟩ := (outside hl hi).mp h
    have hv : m ∈ masks b (axisParity (step u)) := by rw [axisParity_step];exact ha
    have hx : Matches b (step u) m := by
      intro p hp
      change flip u.board u.pos p = _
      rw [flip_other _ (show p ≠ u.pos from fun he => hi (he ▸ hp)),hm _ hp]
    by_cases he : Inside b (step u).pos
    · exact from_outside rfl hl hi he hv hx
    · exact (outside hn he).mpr ⟨m,hv,hx⟩


private theorem grid_mem (p : Point) : p ∈ grid b ↔ Inside b p := by
  constructor
  · intro hp
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hx hy
    simp [Inside,hx,hy]
  · intro hp
    unfold Inside at hp
    refine List.mem_flatMap.mpr ⟨p.2.toNat,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨p.1.toNat,List.mem_range.mpr (by omega),?_⟩⟩
    apply Prod.ext <;> simp only <;> omega

private theorem cells_mem {m : Nat} {u : State} (hm : Matches b u m) (p : Point) :
    p ∈ cells b m ↔ Inside b p ∧ u.board p = true := by
  rw [cells,List.mem_filter,grid_mem]
  exact and_congr_right fun hp => by rw [hm _ hp]

theorem cap_cost (b : Bool) (s : State) (n : Nat)
    (hs : ¬ Inside b s.pos) (ht : ¬ Inside b (run s n).pos)
    (hi : ∀ p, Inside b p → s.board p = false)
    (hl : ∀ i ≤ n, Legal b (run s i).pos)
    (hg : ∀ p, Inside b p → Gap b p → (run s n).board p = false)
    (he : ∃ p, Inside b p ∧ Edge b p ∧ (run s n).board p = true) :
    ∃ xs : List Point, xs.Nodup ∧ cost b ≤ xs.length ∧
      ∀ p ∈ xs, Inside b p ∧ (run s n).board p = true := by
  have h (i : Nat) (hii : i ≤ n) : Safe b (run s i) := by
    induction i with
    | zero =>
      apply (outside (hl 0 (by omega)) hs).mpr
      refine ⟨0,seed b _,?_⟩
      intro q hq
      rw [run_zero,hi _ hq]
      exact (Nat.testBit_lt_two_pow (Nat.pow_pos (by decide))).symm
    | succ i ih => exact step_safe (ih (by omega)) (hl _ (by omega)) (hl _ hii)
  obtain ⟨m,ha,hm⟩ := (outside (hl n (Nat.le_refl _)) ht).mp (h n (Nat.le_refl _))
  have hc := ((Bool.and_eq_true _ _).mp (passed ha)).2
  obtain ⟨p,hp,he,hb⟩ := he
  have hg' : (cells b m).any (fun q => decide (Gap b q)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨q,hq,hgq⟩ := List.any_eq_true.mp hh
    obtain ⟨hqi,hqb⟩ := (cells_mem hm q).mp hq
    rw [hg q hqi (of_decide_eq_true hgq)] at hqb;contradiction
  have he' : (cells b m).any (fun q => decide (Edge b q)) = true :=
    List.any_eq_true.mpr ⟨p,(cells_mem hm p).mpr ⟨hp,hb⟩,decide_eq_true he⟩
  simp only [hg',he',Bool.not_true,Bool.false_or,decide_eq_true_eq] at hc
  exact ⟨cells b m,List.filter_sublist.nodup (show (grid b).Nodup by cases b <;> decide),
    hc,fun q hq => (cells_mem hm q).mp hq⟩

end LangtonsAnt.LowBlack.Caps

