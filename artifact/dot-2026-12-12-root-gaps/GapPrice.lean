import GapHeight

/-!
# A logarithmic empty block from high local time

The cap is independent of both the initial board and the window
length. Stripping non-hits at either endpoint costs no root visit.
-/

namespace LangtonsAnt.RangePower.Root.Shift

variable {s : State} {n m T w L : Nat} {p : Point}

theorem Meets.cut (hm : Meets s n p L) (ht : T+m≤n) : Meets (run s T) m p L := by
  intro i hi
  obtain ⟨j,h₁,h₂,hp⟩ := hm (T+i) (by omega)
  refine ⟨j-T,by omega,by omega,?_⟩
  rw [←run_add,Nat.add_sub_of_le (by omega : T≤j)]
  exact hp

theorem Meets.prefix (hm : Meets s n p L) (ht : m≤n) : Meets s m p L :=
  fun i hi => hm i (Nat.le_trans hi ht)

theorem lipschitz (s : State) (i j : Nat) (h : i≤j) :
    weight (run s j).pos + i ≤ weight (run s i).pos+j ∧
    weight (run s i).pos + i ≤ weight (run s j).pos+j := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases he : i=j+1
    · rw [he];omega
    have hh := ih (by omega)
    have ht := Mouth.Pocket.Ten.unit_step s j
    unfold Mouth.Pocket.Ten.Track.UnitMove Mouth.Pocket.Ten.trace at ht
    unfold weight at hh ⊢
    omega

theorem Meets.limit (hm : Meets s (n+1) p (2*w+1))
    (hs : s.pos=p) (he : (run s n).pos=p) :
    visits s (n+1) p ≤ price w := by
  apply diagonal
  intro i hi
  by_cases h : i≤w
  · have ht := (lipschitz s 0 i (Nat.zero_le _)).1
    rw [run_zero,hs] at ht
    omega
  by_cases h' : n≤i+w
  · have ht := (lipschitz s i n (by omega)).2
    rw [he] at ht
    omega
  obtain ⟨j,h₁,h₂,hp⟩ := hm (i-w) (by omega)
  rcases Nat.le_total i j with hij|hij
  · have ht := (lipschitz s i j hij).2
    rw [hp] at ht
    omega
  · have ht := (lipschitz s j i hij).1
    rw [hp] at ht
    omega

theorem one_miss (h : s.pos≠p) : visits s 1 p=0 := by
  simp [visits,DiagonalStrip.visitTimes,List.range_succ,h]

theorem occupied (s : State) (n : Nat) (p : Point) (h : Meets s n p (2*w+1)) :
    visits s n p ≤ price w := by
  induction n generalizing s with
  | zero => simp [visits,DiagonalStrip.visitTimes]
  | succ n ih =>
    by_cases hs : s.pos=p
    · by_cases he : (run s n).pos=p
      · exact h.limit hs he
      · rw [split,one_miss he,Nat.add_zero]
        exact ih _ (h.prefix (by omega))
    · rw [Nat.add_comm,split,one_miss hs,Nat.zero_add]
      exact ih _ (h.cut (by omega))

theorem empty_interval (hv : price w < visits s n p) :
    ∃ i, i+(2*w+1)≤n ∧ visits (run s i) (2*w+1) p=0 :=
  miss (fun h => Nat.not_lt_of_ge (occupied _ _ _ h) hv)

theorem universal (a b K w : Nat) (h : K ≤ b*(2*w+1))
    (h₀ : ∀ s p n, a*visits s n p ≤ b*n+K)
    (s : State) (p : Point) (n : Nat) :
    (a*price w + (b*(2*w+1)-K))*visits s n p ≤ b*price w*n+b*price w*(2*w+1) :=
  surgery (Nat.succ_pos _) h h₀ occupied s p n

end LangtonsAnt.RangePower.Root.Shift
