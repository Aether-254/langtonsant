import OuterGate
import FrontierSevenCheck

/-! ## Exact terminal mask for any legal finite path -/

namespace LangtonsAnt.LowBlack.OuterCap
open VirginCorner.Gate (Cover heading)
open VirginCorner

private theorem shelf_walk (c : Cover) (n m t : Nat) :
    walk .shelf c n m t = Gate.walk .seven c n m t := by
  induction n generalizing m t with
  | zero => rfl
  | succ n ih =>
    rw [walk,Gate.walk]
    simp only [ih]
    rfl

theorem shelf_verified : Verified .shelf Gate.Seven.masks := by
  have hv := Gate.Seven.certified
  have ht : (entries .shelf).all (fun e =>
      tag .shelf e.1 e.2 == Gate.tag .seven e.1 e.2) = true := by decide +kernel
  refine ⟨hv.1,fun m hm => ?_⟩
  have hl := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (hv.2 m hm)).1
  apply List.all_eq_true.mpr
  intro e he
  have hx := List.all_eq_true.mp ht e he
  rw [eq_of_beq hx,shelf_walk]
  exact hl e he

theorem grid_mem (b : Box) (p : Point) : p ∈ grid b ↔ Inside b p := by
  constructor
  · intro hp
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hx hy
    unfold Inside; simp only; omega
  · intro hp
    unfold Inside at hp
    refine List.mem_flatMap.mpr ⟨p.1.toNat,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨p.2.toNat,List.mem_range.mpr (by omega),?_⟩⟩
    apply Prod.ext <;> simp only <;> omega

private def jumpValid (b : Box) : Bool :=
  (grid b).all fun p => [Direction.north,.east,.south,.west].all fun d =>
    [false,true].all fun k =>
      let e := turn k d
      decide (jump b (tag b p d) k = tag b (move p e) e)

set_option maxHeartbeats 3000000 in
private theorem jumps (b : Box) : jumpValid b = true := by cases b <;> decide +kernel

private theorem correct {b : Box} {p : Point} (h : Inside b p) (k : Bool) (d : Direction) :
    jump b (tag b p d) k = tag b (move p (turn k d)) (turn k d) := by
  have hd := List.all_eq_true.mp (show (grid b).all _ = true from jumps b)
    p ((grid_mem b p).mpr h)
  have hk := List.all_eq_true.mp hd d (by cases d <;> simp)
  exact of_decide_eq_true (List.all_eq_true.mp hk k (by cases k <;> simp))

private theorem idx_inj {b : Box} {p q : Point} (hp : Inside b p) (hq : Inside b q)
    (he : idx b p = idx b q) : p = q := by
  cases b <;> simp [Inside,idx,width,height] at he hp hq <;> apply Prod.ext <;> omega

structure Matches (b : Box) (u : State) (m : Nat) : Prop where
  exact_bit : ∀ p, Inside b p → u.board p = m.testBit (idx b p)
  finite : ∀ i, m.testBit i = true → ∃ p, Inside b p ∧ idx b p = i

private theorem matches_step {b : Box} {u : State} {m : Nat} (hm : Matches b u m)
    (hi : Inside b u.pos) : Matches b (step u) (m ^^^ 2^idx b u.pos) := by
  constructor
  · intro p hp
    change flip u.board u.pos p = _
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases he : p = u.pos
    · subst p;simp [hm.exact_bit _ hi]
    · have hh : idx b u.pos ≠ idx b p := fun h => he (idx_inj hp hi h.symm)
      simp [flip_other _ he,hm.exact_bit p hp,hh]
  · intro i hh
    by_cases he : idx b u.pos = i
    · exact ⟨_,hi,he⟩
    · exact hm.finite i (by simpa [Nat.testBit_xor,Nat.testBit_two_pow,he] using hh)

private def Safe (b : Box) (c : Cover) (u : State) :=
  ∃ m, Matches b u m ∧ ∃ n, walk b c n m (tag b u.pos u.dir) = true

private theorem outside {b : Box} {c : Cover} {u : State}
    (hl : Legal b u.pos) (ho : ¬ Inside b u.pos) :
    Safe b c u ↔ ∃ m, c.has m = true ∧ Matches b u m := by
  constructor
  · rintro ⟨m,hm,n,hn⟩
    refine ⟨m,?_,hm⟩
    cases n <;> simpa [walk,tag,ho,hl] using hn
  · rintro ⟨m,ha,hm⟩
    exact ⟨m,hm,0,by simp [walk,tag,hl,ho,ha]⟩

private theorem entry {b : Box} {p q : Point} {d : Direction}
    (h : move p d = q) (hl : Legal b p) (ho : ¬ Inside b p) (hi : Inside b q) :
    (q,d) ∈ entries b := by
  have hh : (q.1 = 0 ∧ d = .east) ∨
      (q.2 = (height b : Int)-1 ∧ d = .south) := by
    subst q
    cases b <;> cases d <;> simp [move,Legal,Inside,width,height] at hl ho hi ⊢ <;> omega
  unfold Inside at hi
  rcases hh with ⟨hx,rfl⟩ | ⟨hy,rfl⟩
  · apply List.mem_append.mpr
    refine .inl (List.mem_map.mpr ⟨q.2.toNat,List.mem_range.mpr (by omega),?_⟩)
    simp [Prod.ext_iff];omega
  · unfold entries
    apply List.mem_append.mpr
    refine .inr (List.mem_map.mpr ⟨q.1.toNat,List.mem_range.mpr (by omega),?_⟩)
    simp [Prod.ext_iff];omega

private theorem step_safe {b : Box} {c : Cover} {u : State}
    (hv : Verified b c) (ha₀ : axisParity u = 0) (h : Safe b c u)
    (hl : Legal b u.pos) (hn : Legal b (step u).pos) : Safe b c (step u) := by
  by_cases hi : Inside b u.pos
  · obtain ⟨m,hm,t,ht⟩ := h
    have hw : 4 ≤ tag b u.pos u.dir ∧ (tag b u.pos u.dir - 4) / 4 = idx b u.pos := by
      simp only [tag,hl,not_true,ite_false,hi,ite_true]
      have ha : heading u.dir < 4 := by cases u.dir <;> decide
      omega
    cases t with
    | zero =>
      rw [walk] at ht
      simp [show tag b u.pos u.dir ≠ 0 by omega,show tag b u.pos u.dir ≠ 1 by omega] at ht
    | succ t =>
      refine ⟨_,matches_step hm hi,t,?_⟩
      rw [walk,ite_eq_right (show tag b u.pos u.dir ≠ 0 by omega),
        ite_eq_right (show tag b u.pos u.dir ≠ 1 by omega),hw.2] at ht
      dsimp only at ht
      rw [← hm.exact_bit _ hi,correct hi] at ht
      exact ht
  · obtain ⟨m,ha,hm⟩ := (outside hl hi).mp h
    have hx : Matches b (step u) m := by
      refine ⟨?_,hm.finite⟩
      intro p hp
      change flip u.board u.pos p = _
      rw [flip_other _ (show p ≠ u.pos from fun he => hi (he ▸ hp)),hm.exact_bit _ hp]
    by_cases he : Inside b (step u).pos
    · have ht := List.all_eq_true.mp (hv.2 m ha)
        _ (entry (q := (step u).pos) (d := (step u).dir) rfl hl hi he)
      refine ⟨m,hx,128,?_⟩
      rw [ite_eq_left (show axisParity ⟨blank.board,(step u).pos,(step u).dir⟩ =
        0 from (axisParity_step u).trans ha₀)] at ht
      exact ht
    · exact (outside hn he).mpr ⟨m,ha,hx⟩

theorem outcome {b : Box} {c : Cover} (s : State) (n : Nat)
    (hv : Verified b c) (ha : axisParity s = 0)
    (hs : ¬ Inside b s.pos) (ht : ¬ Inside b (run s n).pos)
    (hi : ∀ p, Inside b p → s.board p = false)
    (hl : ∀ i ≤ n, Legal b (run s i).pos) :
    ∃ m, c.has m = true ∧ Matches b (run s n) m := by
  have h (i : Nat) (hii : i ≤ n) : Safe b c (run s i) := by
    induction i with
    | zero =>
      apply (outside (hl 0 (by omega)) hs).mpr
      refine ⟨0,hv.1,?_,?_⟩
      · intro q hq
        rw [run_zero,hi _ hq]
        exact (Nat.testBit_lt_two_pow (Nat.pow_pos (by decide))).symm
      · simp
    | succ i ih =>
      exact step_safe hv (by rw [axisParity_run,ha]) (ih (by omega)) (hl _ (by omega)) (hl _ hii)
  exact (outside (hl n (Nat.le_refl _)) ht).mp (h n (Nat.le_refl _))

end LangtonsAnt.LowBlack.OuterCap
