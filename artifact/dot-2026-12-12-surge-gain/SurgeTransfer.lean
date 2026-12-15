import SurgePermit

/-!
# Capped transfer on all components

A single fork settles every scale below it. A bad run without such
a fork pays the new length term and reuses the previous transfer.
-/

namespace LangtonsAnt.RangePower.Surge.Permit
open Profile (line line_point levels levels_add levels_mul loss drops)
noncomputable section

variable {u v : Int → Nat} {k J C D H a n j : Nat} {l x : Int}
variable (P : Permit u v k J C D H)

private theorem merge {r s p q b c d e : Nat}
    (h₁ : D*p ≤ D*q + b) (h₂ : D*c ≤ D*d + e) :
    D*(r*p+s*c) ≤ D*(r*q+s*d) + (r*b+s*e) := by
  have hu := Nat.add_le_add (Nat.mul_le_mul_left r h₁) (Nat.mul_le_mul_left s h₂)
  rw [Nat.mul_add,Nat.mul_add s] at hu
  rw [Nat.mul_add,Nat.mul_add D (r*q),Nat.mul_left_comm D r,Nat.mul_left_comm D r q,
    Nat.mul_left_comm D s,Nat.mul_left_comm D s d]
  omega

theorem run_charge (hj : j≤k) (hl : u (l-1)<a) (hr : u (l+n)<a)
    (hh : ∀ x : Int, l≤x → x<l+n → a≤u x) :
    D*line l n (award j u a) ≤
      D*line l n (award j v a) + line l n (P.debt j a) := by
  induction j with
  | zero =>
    rcases P.pass hj hl hr hh with hs | ht
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (ceiling _ hh) hs))
        (Nat.le_add_right _ _)
    · exact ht
  | succ j ih =>
    rcases P.pass hj hl hr hh with hs | ht
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (ceiling _ hh) hs))
        (Nat.le_add_right _ _)
    · rw [expand,expand,unpack]
      exact merge (ih (by omega)) ht

theorem transfer (hl : u (l-1)<a) (hr : u (l+n)<a) :
    D*line l n (award k u a) ≤
      D*line l n (award k v a) + line l n (P.debt k a) := by
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases hc : ∃ p : Int, l≤p ∧ p<l+n ∧ u p<a
    · obtain ⟨p,hp,he,hc⟩ := hc
      have hv := Nat.lt_of_le_of_lt (P.down _) hc
      have h₁ := ih (p-l).toNat (by omega) hl (by rwa [show l+↑(p-l).toNat=p by omega])
      have h₂ := ih (l+n-(p+1)).toNat (by omega) (l:=p+1)
        (by rwa [show p+1-1=p by omega])
        (by rwa [show p+1+↑(l+n-(p+1)).toNat=l+n by omega])
      rw [line_point (award k u a) hp he,line_point (award k v a) hp he,
        line_point (P.debt k a) hp he,absent hc,absent hv,Nat.add_zero,Nat.add_zero,
        Nat.mul_add,Nat.mul_add D]
      omega
    · exact P.run_charge (Nat.le_refl _) hl hr (fun x hx he =>
        Nat.le_of_not_gt (fun hu => hc ⟨x,hx,he,hu⟩))

private theorem shallow_count (R H : Nat) (u v : Int → Nat) (x : Int) :
    levels H (fun a => loss R u v a x) ≤ (R+1)*drops u v x := by
  by_cases he : v x<u x
  · rw [drops,ite_eq_left he,Nat.mul_one]
    suffices aux : levels H (fun a => loss R u v a x) ≤ min H (u x)+(R+1)-u x by omega
    induction H with
    | zero => simp [levels]
    | succ H ih => rw [levels,loss];split <;> omega
  · have hz (a : Nat) : loss R u v a x=0 := by unfold loss;split <;> omega
    simp only [hz,Profile.levels_const,Nat.mul_zero,Nat.zero_le]

theorem fee_bound (hj : j≤k) (x : Int) :
    levels H (fun a => P.fee j a x) ≤ (radius j + (J+C+1))*(D*drops u v x) := by
  unfold fee
  rw [levels_add,levels_mul,show radius j + (J+C+1) = radius j+J+1+C by omega,
    Nat.add_mul]
  apply Nat.add_le_add
  · rw [Nat.mul_left_comm (radius j+J+1) D]
    exact Nat.mul_le_mul_left _ (shallow_count _ _ _ _ _)
  · rw [←Nat.mul_assoc,Nat.mul_comm C D];exact P.price j hj x

end
end LangtonsAnt.RangePower.Surge.Permit
