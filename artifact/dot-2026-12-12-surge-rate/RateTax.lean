import RateRun

/-!
# Dyadic charge for long erased intervals

A column can be charged at many levels, but exponentially less
when its original height is further above the level. Denominators
are cleared before summing.
-/

namespace LangtonsAnt.RangePower.Surge.Rate
open Profile (levels levels_mono levels_const drops line line_const line_mono line_sub)
noncomputable section

def tax (u v : Int → Nat) (M J j a : Nat) (x : Int) :=
  if v x<a+radius j ∧ a+radius j+J ≤ u x then 2^(M+1+(a+radius j+J)-u x) else 0

variable {u v : Int → Nat} {k J M H j a e n : Nat} {x l p : Int}

private theorem geometric (hm : u x ≤ M) (v : Int → Nat) (J j H : Nat) :
    levels H (fun a => tax u v M J j a x) ≤ 2^(M+2+min (u x) (H+radius j+J)-u x) := by
  induction H with
  | zero => exact Nat.zero_le _
  | succ H ih =>
    rw [levels]
    change levels H (fun a => tax u v M J j a x) + tax u v M J j (H+1) x ≤ _
    unfold tax
    split
    · rename_i ht
      have h₁ : M+2+min (u x) (H+radius j+J)-u x = M+1+(H+1+radius j+J)-u x := by omega
      have h₂ : M+2+min (u x) (H+1+radius j+J)-u x =
          (M+1+(H+1+radius j+J)-u x)+1 := by omega
      rw [h₁] at ih
      rw [h₂,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add_right ih _
    · exact Nat.le_trans ih (Nat.pow_le_pow_right (by decide) (by omega))

theorem price (hm : u x≤M) (v : Int → Nat) (J j H : Nat) :
    levels H (fun a => tax u v M J j a x) ≤ 2^M*4*drops u v x := by
  unfold drops
  split
  · rw [Nat.mul_one,show 2^M*4=2^(M+2) by rw [Nat.pow_add]]
    exact Nat.le_trans (geometric hm v J j H)
      (Nat.pow_le_pow_right (by decide) (by omega))
  · rename_i ht
    rw [Nat.mul_zero,←Nat.mul_zero H,←levels_const]
    apply levels_mono
    intro i _ _
    unfold tax
    split <;> omega

theorem pay (he : e≤M) (hp : l≤p) (hr : p+↑(span j*2^e)≤l+n)
    (hw : ∀ w, p≤w → w<p+↑(span j*2^e) →
      a+radius j+J ≤ u w ∧ u w ≤ a+radius j+J+1+e ∧ v w<a+radius j) :
    2^M*span j ≤ line l n (tax u v M J j a) := by
  have h : 2^M*span j = line p (span j*2^e) (fun _ => 2^(M-e)) := by
    rw [line_const,Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le he,Nat.mul_comm]
  rw [h]
  apply Nat.le_trans _ (line_sub _ hp hr)
  apply line_mono
  intro w hl hu
  obtain ⟨h₁,h₂,h₃⟩ := hw w hl hu
  rw [tax,ite_eq_left ⟨h₃,h₁⟩]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end LangtonsAnt.RangePower.Surge.Rate
