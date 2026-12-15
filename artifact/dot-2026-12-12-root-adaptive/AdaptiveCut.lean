import AdaptiveCap

/-!
# A strict gain from bounded patches

Each cut deletes d consecutive misses. The two surviving intervals
inherit exactly the same list; neither may change that list between
queries. The original intercept K is preserved. An additional
slope estimate buys a strict gain when b*d>K.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)
noncomputable section

variable {s : State} {n d m a b K C V : Nat} {A : List Point}

def Local (A : List Point) (s : State) (n m a b K d : Nat) : Prop :=
  ∀ i t, i+t≤n → b*t+K<a*cap m d → a*inside A (run s i) t ≤ b*t+K

theorem Local.cut (h : Local A s n m a b K d) {i t : Nat} (hi : i+t≤n) :
    Local A (run s i) t m a b K d := by
  intro j k hj
  rw [←run_add]
  exact h (i+j) k (by omega)

private theorem strengthen (hK : K≤b*d)
    (hv : a*V ≤ b*n+K) (hc : V ≤ C) :
    (a*C+(b*d-K))*V ≤ b*C*n + b*C*d := by
  calc
    _ = C*(a*V) + (b*d-K)*V := by
      rw [Nat.add_mul,Nat.mul_comm a C,Nat.mul_assoc]
    _ ≤ C*(b*n+K) + (b*d-K)*C :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hv) (Nat.mul_le_mul_left _ hc)
    _ = b*C*n + (K+(b*d-K))*C := by
      rw [Nat.mul_add,Nat.add_mul,←Nat.mul_assoc,Nat.mul_comm C b,
        Nat.mul_comm C K,Nat.add_assoc]
    _ = _ := by rw [Nat.add_sub_of_le hK];ac_rfl

theorem surgery (hd : 0<d) (hK : K≤b*d) (hm : A.length≤m)
    (h : Local A s n m a b K d) :
    a*inside A s n ≤ b*n+K ∧
    (a*cap m d+(b*d-K))*inside A s n ≤ b*cap m d*n + b*cap m d*d := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases he : Meets A s n d
    · have hc := he.bound hm
      have ht : a*inside A s n ≤ b*n+K := by
        by_cases hs : b*n+K<a*cap m d
        · simpa using h 0 n (by omega) hs
        · exact Nat.le_trans (Nat.mul_le_mul_left _ hc) (Nat.le_of_not_gt hs)
      exact ⟨ht,strengthen hK ht hc⟩
    obtain ⟨i,hi,hz⟩ := miss he
    obtain ⟨ht,h₁⟩ := ih i (by omega) (s:=s) (by simpa using h.cut (i:=0) (t:=i) (by omega))
    let r := n-(i+d)
    have hr : r<n := by unfold r;omega
    obtain ⟨hu,h₂⟩ := ih r hr (s:=run s (i+d)) (h.cut (by unfold r;omega))
    have hn : i+d+r=n := Nat.add_sub_of_le hi
    rw [←hn,split,split A s i d,hz,Nat.add_zero]
    simp only [Nat.mul_add]
    omega

theorem improve (hd : 0<d) (hK : K≤b*d) (hm : A.length≤m)
    (h : ∀ s A, A.length≤m → ∀ n, a*inside A s n ≤ b*n+K) (s : State) (n : Nat) :
    (a*cap m d+(b*d-K))*inside A s n ≤ b*cap m d*n + b*cap m d*d :=
  (surgery hd hK hm (fun _ t _ _ => h _ _ hm t)).2

end
end LangtonsAnt.RangePower.Root.Adaptive
