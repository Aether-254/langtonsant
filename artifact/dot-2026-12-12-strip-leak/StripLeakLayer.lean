import StripLeakWalls

/-!
# Summing the boundary layers

For k = ⌈H/2⌉ and depth d the budget for each horizontal slice is
the sum of 4((4k+1)^j − 1) over 1 ≤ j ≤ d. The displayed closed
form needs no division and follows by telescoping.
-/

namespace LangtonsAnt.StripFive.Leak

def shell (k : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => shell k d + (4*(4*k+1)^(d+1)-4)

theorem shell_eq (k d : Nat) :
    k * shell k d + 4*k*(d+1) + 1 = (4*k+1)^(d+1) := by
  induction d with
  | zero => simp [shell]
  | succ d ih =>
    have h : 1≤(4*k+1)^(d+1) := Nat.pow_pos (by omega)
    have he : k * (4*(4*k+1)^(d+1)-4) + 4*k = (4*k+1)^(d+1)*(4*k) := by
      rw [Nat.mul_comm 4 k] at h ⊢
      rw [←Nat.mul_add,Nat.sub_add_cancel (by omega),←Nat.mul_assoc,Nat.mul_comm (k*4)]
    rw [shell,Nat.mul_add,Nat.pow_succ _ (d+1),Nat.mul_add _ (4*k) 1,Nat.mul_one,
      Nat.mul_succ (4*k) (d+1)]
    omega

variable {X B : Int} {s : State} {n H : Nat}

theorem times_succ (s : State) (n : Nat) (f : Int → Bool) :
    (times s (n+1) f).length =
      (times (step s) n f).length + if f s.pos.1 then 1 else 0 := by
  have he : (fun i => f (run s i).pos.1) ∘ Nat.succ =
      (fun i => f (run (step s) i).pos.1) := by
    funext i
    change f (run s (i+1)).pos.1=_
    rw [Nat.add_comm i 1,run_add]
    rfl
  unfold times
  rw [List.range_succ_eq_map,List.filter_cons,List.filter_map,he,run_zero]
  split <;> simp

def left (Z : Int) (s : State) (n : Nat) : Nat :=
  (times s n (fun x => decide (x<Z))).length

theorem left_split (Z : Int) (s : State) (n : Nat) :
    left (Z+1) s n = left Z s n + (times s n (fun x => decide (x=Z))).length := by
  unfold left
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [times_succ,times_succ,times_succ,ih]
    simp only [decide_eq_true_eq]
    split <;> split <;> split <;> omega

theorem Wall.layer (h : Wall s n X B H) (d : Nat) :
    left (X+d) s n ≤ H * shell ((H+1)/2) d := by
  induction d with
  | zero =>
    have he : times s n (fun x => decide (x<X)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨hm,he⟩ := List.mem_filter.mp hi
      have hh := (h.box i (List.mem_range.mp hm)).1
      exact (Int.not_lt.mpr hh) (of_decide_eq_true he)
    simp [left,he]
  | succ d ih =>
    have he := h.column (X+d) (d:=d+1) (by omega)
    rw [show X+↑(d+1)=X+(d:Int)+1 by omega,left_split,shell,Nat.mul_add]
    omega

end LangtonsAnt.StripFive.Leak
