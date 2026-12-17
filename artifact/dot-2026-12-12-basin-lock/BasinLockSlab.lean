import BasinLockTime

/-!
# Exact one-sided debt in a nonperiodic prefix

The interval of observed columns is [A,B). The fence is
[A,B] in ranks r through r+2 and [A+1,B+1] in rank r+3.
Prefix times are [0,n); the continuation begins at n.
-/
namespace LangtonsAnt.Basin.Lock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dam

variable {s : State} {q : Bool} {A B C r : Int} {m : Nat} {P : Int → Prop}

noncomputable def amount (s : State) (q : Bool) (A B r : Int) (n : Nat) :=
  (events (wall s q A B r) n).length

noncomputable def debit (s : State) (q : Bool) (A B r : Int) (n : Nat) :=
  count (B-A).toNat (amount s q A B r n) 2

theorem owed (a : Rim s q A B r) (n : Nat) :
    Credit (debit s q A B r n) (Fence s q A B r) := by
  have h := sampled a (observed a n)
  rw [List.length_map] at h
  exact h

theorem returns (a : Rim s q A B r) (n : Nat) :
    Credit (debit s q A B r n - (events (Fence s q A B r) n).length)
      (fun i => n≤i ∧ Fence s q A B r i) :=
  due (owed a n) n

theorem paid {F : Nat → Prop} {k n : Nat} (u : Credit k F)
    (h : ∀ i, n≤i → ¬F i) : k≤(events F n).length := by
  apply Nat.le_of_not_gt
  intro e
  obtain ⟨i,t,f⟩ := (due u n).occupied (by omega)
  exact h i t f

theorem cleared (a : Rim s q A B r) {n : Nat} (h : ∀ i, n≤i → ¬Fence s q A B r i) :
    9*amount s q A B r n ≤ (events (Fence s q A B r) n).length+4 ∧
    31*amount s q A B r n ≤ 3*(events (Fence s q A B r) n).length+3*(B-A).toNat+13 := by
  have e := paid (owed a n) h
  unfold debit at e
  have := floor (B-A).toNat (amount s q A B r n) 2
  omega

end LangtonsAnt.Basin.Lock
