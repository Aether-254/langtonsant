import LowSnapshots

/-!
# Balls in the space of complete boards

The center is any fixed board, possibly of infinite support. Two hits
to the same radius-k ball force the head positions to be at sup distance
at most k+1, even if the elapsed time is very large.
-/
namespace LangtonsAnt.Hamming
open BoardTrace

def Ball (c : Board) (k : Nat) (s : State) : Prop :=
  ∃ xs : List Point, xs.length ≤ k ∧ Covers s.board c xs

def Near (L : Nat) (p q : Point) : Prop :=
  (p.1-q.1).natAbs ≤ L ∧ (p.2-q.2).natAbs ≤ L

def Localized (c : Board) (k L : Nat) (s : State) : Prop :=
  Ball c k s ∧ ∀ p, s.board p ≠ c p → Near L p s.pos

def Remote (c : Board) (k L : Nat) (s : State) : Prop :=
  Ball c k s ∧ ∃ p, s.board p ≠ c p ∧ ¬ Near L p s.pos

theorem white_ball (k : Nat) (s : State) :
    Ball (fun _ => false) k s ↔ LowBlack.Few s k := by
  simp [Ball,Covers,LowBlack.Few]

private theorem midpoint_error (s : State) : Near 1 (middle s) (2*s.pos.1,2*s.pos.2) := by
  cases hd : s.dir <;> simp only [Near,middle,hd,move] <;> omega

theorem head_of_ball {s : State} {c : Board} {k n : Nat}
    (h₀ : Ball c k s) (h₁ : Ball c k (run s n)) :
    Near (k+1) (run s n).pos s.pos := by
  obtain ⟨xs,hx,hc⟩ := h₀
  obtain ⟨ys,hy,hd⟩ := h₁
  obtain ⟨qs,hn,he⟩ := run_cover s n
  let zs := qs.filter fun p => decide (s.board p ≠ (run s n).board p)
  have hz : Covers s.board (run s n).board zs :=
    fun p h => List.mem_filter.mpr ⟨he p h,decide_eq_true h⟩
  have hs : zs ⊆ xs ++ ys := by
    intro p hp
    have h := of_decide_eq_true (List.mem_filter.mp hp).2
    apply List.mem_append.mpr
    by_cases ha : s.board p = c p
    · exact Or.inr (hd p (fun hb => h (ha.trans hb.symm)))
    · exact Or.inl (hc p ha)
  have hq : zs.Nodup := hn.filter _
  have hl := hq.length_le_of_subset hs
  rw [List.length_append] at hl
  have h₁ := midpoint_distance false s n hq hz
  have h₂ := midpoint_distance true s n hq hz
  have e := midpoint_error s
  have f := midpoint_error (run s n)
  simp only [coord,Bool.false_eq_true,ite_false,ite_true,Near] at h₁ h₂ e f ⊢
  omega

theorem heads {s : State} {c : Board} {k i j : Nat}
    (hi : Ball c k (run s i)) (hj : Ball c k (run s j)) :
    Near (k+1) (run s j).pos (run s i).pos := by
  rcases Nat.le_total i j with h | h
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add] at hj ⊢
    exact head_of_ball hi hj
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add] at hi ⊢
    have := head_of_ball hj hi
    unfold Near at *
    omega

open Classical in
noncomputable def slots (P : State → Prop) (s : State) (n : Nat) : List Nat :=
  (List.range n).filter (fun i => decide (P (run s i)))

noncomputable def count (P : State → Prop) (s : State) (n : Nat) : Nat :=
  (slots P s n).length

theorem mem_slots {P : State → Prop} {s : State} {i n : Nat} :
    i ∈ slots P s n ↔ i < n ∧ P (run s i) := by
  simp [slots]

theorem count_le (P : State → Prop) (s : State) (n : Nat) :
    count P s n ≤ n :=
  Nat.le_trans (List.length_filter_le _ _) (by simp)

open Classical in
theorem count_step (P : State → Prop) (s : State) (n : Nat) :
    count P s (n+1) = count P s n + if P (run s n) then 1 else 0 := by
  by_cases h : P (run s n) <;> simp [count,slots,List.range_succ,h]

theorem count_add (P : State → Prop) (s : State) (m n : Nat) :
    count P s (m+n) = count P s m + count P (run s m) n := by
  induction n with
  | zero => simp [count,slots]
  | succ n ih =>
    rw [← Nat.add_assoc,count_step,count_step P (run s m),ih,run_add,Nat.add_assoc]

theorem count_split (c : Board) (k L : Nat) (s : State) (n : Nat) :
    count (Ball c k) s n = count (Localized c k L) s n + count (Remote c k L) s n := by
  induction n with
  | zero => simp [count,slots]
  | succ n ih =>
    rw [count_step,count_step,count_step,ih]
    by_cases h : Ball c k (run s n)
    · by_cases hl : ∀ p, (run s n).board p ≠ c p → Near L p (run s n).pos
      · have hn : ¬ Remote c k L (run s n) := by
          rintro ⟨_,p,hp,hh⟩; exact hh (hl p hp)
        rw [ite_eq_left h,ite_eq_left (show Localized c k L (run s n) from ⟨h,hl⟩),ite_eq_right hn]
        omega
      · have hn : ¬ Localized c k L (run s n) := fun he => hl he.2
        simp only [Classical.not_forall] at hl
        obtain ⟨p,hp,hd⟩ := hl
        have hr : Remote c k L (run s n) := ⟨h,p,hp,hd⟩
        rw [ite_eq_left h,ite_eq_right hn,ite_eq_left hr]
        omega
    · simp [Localized,Remote,h]

end LangtonsAnt.Hamming
