import NameCount

/-!
# Disjoint charging between unequal physical periods
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

private theorem charge_split (ys : List Nat) (p : Nat) :
    ys.count p+(ys.filter (fun y => y != p)).length=ys.length := by
  rw [List.count_eq_length_filter]
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [bne] at ih ⊢
    cases he : y == p <;>
      simp only [List.filter,he,Bool.not_true,Bool.not_false,List.length_cons] <;> omega

private theorem charge_rest {p t : Nat} (ys : List Nat) (h : t≠p) :
    (ys.filter (fun y => y != p)).count t=ys.count t := by
  rw [List.count_eq_length_filter,List.filter_filter,List.count_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro y _
  by_cases he : y=t
  · subst y;simp [h]
  simp [he]

theorem disjoint_charges {ps ys : List Nat} {q : Nat} (hd : ps.Nodup)
    (h : ∀ p∈ps, p≤q*(ys.count p)) : ps.sum≤q*ys.length := by
  induction ps generalizing ys with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := List.nodup_cons.mp hd
    have hrest : ps.sum≤q*(ys.filter (fun y => y != p)).length := by
      apply ih ht
      intro t hm
      rw [charge_rest ys (show t≠p from fun he => hp (he ▸ hm))]
      exact h t (List.mem_cons_of_mem p hm)
    rw [List.sum_cons,←charge_split ys p,Nat.mul_add]
    exact Nat.add_le_add (h p List.mem_cons_self) hrest

theorem dedup_distinct (ps : List Nat) : ps.eraseDups.Nodup := by
  suffices ∀ n, ∀ xs : List Nat, xs.length≤n → xs.eraseDups.Nodup from
    this _ ps (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hx
    rw [List.eq_nil_of_length_eq_zero (by omega : xs.length=0)]
    exact List.nodup_nil
  | succ n ih =>
    intro xs hx
    cases xs with
    | nil => exact List.nodup_nil
    | cons x xs =>
      rw [List.eraseDups_cons,List.nodup_cons]
      constructor
      · intro h
        have hh := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
        simp at hh
      rw [List.length_cons] at hx
      exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by omega))

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.disjoint_charges
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.dedup_distinct
