import MomentTail

/-!
# Integrating the gap tails

For actual return gaps d the two weights 9^(d/4) and 3^(d/2)
agree. The truncated sum admits a simple recurrence with
increment 8·9^w per gap longer than 4w.
-/

namespace LangtonsAnt.RangePower.Root.Shift.Return

def mark (k : Nat) (ds : List Nat) :=
  (ds.map (fun d => 9^(min k (d/4)))).sum

def moment (ds : List Nat) := (ds.map (fun d => 3^(d/2))).sum

def Clock (ds : List Nat) := ∀ d ∈ ds, 0<d ∧ d=4*(d/4)

variable {ds : List Nat} {w : Nat}

theorem Clock.base (h : Clock ds) : mark 1 ds = 9*ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    have hh := ih (fun _ ht => h _ (List.mem_cons_of_mem _ ht))
    simp only [mark,List.map_cons,List.sum_cons,List.length_cons] at hh ⊢
    rw [show min 1 (d/4)=1 by omega,Nat.pow_one,hh]
    omega

theorem Clock.increment (h : Clock ds) (k : Nat) :
    mark (k+1) ds = mark k ds + 8*9^k*tails k ds := by
  induction ds with
  | nil => simp [mark,tails]
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    have hh := ih (fun _ ht => h _ (List.mem_cons_of_mem _ ht))
    simp only [mark,List.map_cons,List.sum_cons] at hh ⊢
    rw [hh,tails,Nat.mul_add]
    by_cases he : 4*k<d
    · rw [ite_eq_left he,Nat.mul_one,show min (k+1) (d/4)=k+1 by omega,
        show min k (d/4)=k by omega,Nat.pow_succ]
      omega
    · rw [ite_eq_right he,Nat.mul_zero,show min (k+1) (d/4)=min k (d/4) by omega]
      omega

theorem Clock.total (h : Clock ds) (k : Nat) : mark k ds ≤ moment ds := by
  induction ds with
  | nil => exact Nat.le_refl 0
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    have hh := ih (fun _ ht => h _ (List.mem_cons_of_mem _ ht))
    simp only [mark,moment,List.map_cons,List.sum_cons] at hh ⊢
    apply Nat.add_le_add _ hh
    rw [show d/2=2*(d/4) by omega,Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0<9) (Nat.min_le_right _ _)

def loss (V w : Nat) := (2*V)/9^w

theorem price_tail {V T : Nat} (h : V≤(2*9^w+1)*(T+1)) :
    4*V ≤ 8*9^w*T+8*9^w + loss V w := by
  by_cases hh : 4*V ≤ 8*9^w*T+8*9^w
  · omega
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one, Nat.mul_assoc 2] at h
  rw [Nat.mul_assoc 8] at hh ⊢
  have he : 4*V-(8*(9^w*T)+8*9^w) ≤ loss V w := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<9))).mpr
    have ht : 4*V-(8*(9^w*T)+8*9^w) ≤ 4*(T+1) := by omega
    apply Nat.le_trans (Nat.mul_le_mul_right _ ht)
    rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_comm T]
    omega
  omega

theorem loss_step (V w : Nat) : 9*loss V (w+1) ≤ loss V w := by
  unfold loss
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

end LangtonsAnt.RangePower.Root.Shift.Return
