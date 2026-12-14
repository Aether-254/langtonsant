import RecordLocal

/-!
# A lagged XOR bound for binary signals

Count a loss when a one becomes zero at a fixed positive lag. Every
mismatch is a loss or a gain; the number of gains exceeds losses by
at most the lag, even on a finite interval with arbitrary endpoints.
-/
namespace LangtonsAnt.FinitePassage.Span.Signal

def count (f : Nat → Bool) (T n : Nat) : Nat :=
  ((List.range n).filter (fun i => f (T+i))).length

def loss (f : Nat → Bool) (Q t : Nat) : Bool := f t && !f (t+Q)

def change (f : Nat → Bool) (Q t : Nat) : Bool := f t ^^ f (t+Q)

theorem count_zero (f : Nat → Bool) (T : Nat) : count f T 0=0 := rfl

theorem count_succ (f : Nat → Bool) (T n : Nat) :
    count f T (n+1)=count f T n+(if f (T+n) then 1 else 0) := by
  unfold count
  rw [List.range_succ,List.filter_append,List.length_append]
  cases h : f (T+n) <;> simp [h]

theorem count_add (f : Nat → Bool) (T n m : Nat) :
    count f T (n+m)=count f T n+count f (T+n) m := by
  induction m with
  | zero => rw [count_zero,Nat.add_zero,Nat.add_zero]
  | succ m ih =>
    rw [←Nat.add_assoc n m 1,count_succ,ih,count_succ,Nat.add_assoc T n m,Nat.add_assoc]

theorem count_le (f : Nat → Bool) (T n : Nat) : count f T n≤n := by
  unfold count
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem absent {f : Nat → Bool} {T : Nat} (h : ∀ t≥T, f t=false) (n : Nat) :
    count f T n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count_succ,h _ (by omega),ih];rfl

theorem loss_le (f : Nat → Bool) (Q T n : Nat) :
    count (loss f Q) T n≤count f T n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [count_succ,count_succ,loss]
    cases h : f (T+n) <;> simp <;> first | exact ih | (split <;> omega)

theorem loss_balance (f : Nat → Bool) (Q T n : Nat) :
    count (change f Q) T n+count f T n=count f (T+Q) n+2*count (loss f Q) T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_succ,count_succ,count_succ,count_succ,change,loss,
      show T+Q+n=T+n+Q by omega]
    cases h₁ : f (T+n) <;> cases h₂ : f (T+n+Q) <;> simp <;> omega

theorem change_le (f : Nat → Bool) (Q T n : Nat) :
    count (change f Q) T n≤Q+2*count (loss f Q) T n := by
  have hh := loss_balance f Q T n
  have hm := count_add f T Q n
  rw [Nat.add_comm Q n,count_add] at hm
  have := count_le f (T+n) Q
  omega

end LangtonsAnt.FinitePassage.Span.Signal

#print axioms LangtonsAnt.FinitePassage.Span.Signal.loss_balance
#print axioms LangtonsAnt.FinitePassage.Span.Signal.change_le
