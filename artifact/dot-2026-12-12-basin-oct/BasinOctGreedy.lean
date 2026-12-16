import BasinOctCensus

/-!
# Greedy block accounting on intervals and cycles

The first payment chooses a positive length k, and the recursion
starts at X+k. Thus no term contributes to two blocks. At a cyclic
boundary we do not assume the last block lines up with the first:
repeat the list 57 times, leave at most seven uncovered columns,
and use integrality to remove the possible deficit of 56.
-/
namespace LangtonsAnt.Basin.Oct

def cash (f : Int → Nat) (X : Int) : Nat → Nat
  | 0 => 0
  | n+1 => cash f X n+f (X+n)

def Pays (f : Int → Nat) (X : Int) := ∃ k : Nat, 1≤k ∧ k≤8 ∧ 8*k≤cash f X k

def fee (d : Nat) := if 12≤d then 8 else if 9≤d then 7 else if 3≤d then 5 else 3

def work (d : Nat) := 3*d+2*(d-2)+2*(d-8)+(d-11)

variable {f g : Int → Nat} {X : Int} {d k : Nat}

theorem cash_join (f : Int → Nat) (X : Int) (k m : Nat) :
    cash f X (k+m)=cash f X k+cash f (X+k) m := by
  induction m with
  | zero => simp [cash]
  | succ m ih =>
    rw [←Nat.add_assoc k m 1,cash,ih,cash,Int.natCast_add,
      ←Int.add_assoc,Nat.add_assoc]

theorem cash_mono (hf : ∀ x, X≤x → f x≤g x) (d : Nat) :
    cash f X d≤cash g X d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [cash,cash]
    exact Nat.add_le_add ih (hf _ (by omega))

theorem cash_value (L : List Point) (X : Int) (d : Nat) :
    cash (bill L) X d=amount L X d := by
  induction d with
  | zero =>
    have hc : (fun p : Point => decide (X≤p.1 ∧ p.1<X+(0:Nat)))=fun _ => false := by
      funext p;apply decide_eq_false;omega
    rw [cash,amount,hc]
    clear hc
    induction L with
    | nil => rfl
    | cons p L ih => exact ih
  | succ d ih => rw [cash,next_amount,ih]

theorem Earns.lift {L : List Point} (h : Earns L X)
    (hf : ∀ x, X≤x → bill L x≤f x) : Pays f X := by
  obtain ⟨k,hk,hu,ha⟩ := h
  exact ⟨k,hk,hu,Nat.le_trans (by rwa [cash_value]) (cash_mono hf k)⟩

theorem Pays.up (h : Pays f X) (hf : ∀ x, X≤x → f x≤g x) : Pays g X := by
  obtain ⟨k,hk,hu,ha⟩ := h
  exact ⟨k,hk,hu,Nat.le_trans ha (cash_mono hf k)⟩

theorem greedy (f : Int → Nat) (X : Int) (d : Nat)
    (price : Nat → Nat) (zero : price 0=0)
    (next : ∀ (x : Int) (n : Nat), X≤x → x+n=X+d → 0<n →
      ∃ k : Nat, 1≤k ∧ k≤n ∧ price n≤cash f x k+price (n-k)) :
    price d≤cash f X d := by
  induction d using Nat.strongRecOn generalizing X with
  | ind d ih =>
    by_cases hz : d=0
    · rw [hz,zero];exact Nat.zero_le _
    obtain ⟨k,hk,hkd,hp⟩ := next X d (Int.le_refl _) rfl (by omega)
    have hi := ih (d-k) (by omega) (X+k) (fun x n hx hx' hn =>
      next x n (by omega) (by omega) hn)
    have he := cash_join f X k (d-k)
    rw [show k+(d-k)=d by omega] at he
    omega

theorem settle (f : Int → Nat) (X : Int) (d : Nat)
    (next : ∀ (x : Int) (n : Nat), X≤x → x+n=X+d → 0<n →
      fee n≤f x ∨ 8≤n ∧ Pays f x) : work d≤cash f X d := by
  apply greedy _ _ _ _ rfl
  intro x n hx he hn
  rcases next x n hx he hn with h|⟨h8,k,hk,hu,ha⟩
  · refine ⟨1,by omega,by omega,?_⟩
    simp only [cash,Int.natCast_zero,Int.add_zero,Nat.zero_add]
    unfold fee at h
    unfold work
    split at h <;> (try split at h) <;> (try split at h) <;> omega
  · refine ⟨k,hk,by omega,?_⟩
    unfold work
    omega

theorem periodic (f : Int → Nat) (m : Nat)
    (h : ∀ x : Int, f (x+m)=f x) (n : Nat) :
    cash f 0 (m*n)=cash f 0 m*n := by
  have ht (k : Nat) : cash f (0+m) k=cash f 0 k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [cash,cash,ih,show (0:Int)+m+k=0+k+m by omega,h]
  induction n with
  | zero => simp [cash]
  | succ n ih => rw [Nat.mul_succ,Nat.add_comm,cash_join,ht,ih,Nat.mul_succ,Nat.add_comm]

theorem circle (f : Int → Nat) (m : Nat) (per : ∀ x : Int, f (x+m)=f x)
    (step : ∀ x : Int, Pays f x) : 8*m≤cash f 0 m := by
  have hh : 8*(m*57)-56≤cash f 0 (m*57) := by
    apply greedy _ _ _ (fun n => 8*n-56) rfl
    intro x n _ _ hn
    by_cases h : n≤7
    · exact ⟨1,by omega,by omega,by omega⟩
    obtain ⟨k,hk,hu,ha⟩ := step x
    exact ⟨k,hk,by omega,by omega⟩
  rw [periodic f m per] at hh
  omega

end LangtonsAnt.Basin.Oct
