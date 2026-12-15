import PlateauTransfer

/-!
# Uniform charge, independent of the number of scales
-/

namespace LangtonsAnt.RangePower.Surge.Plateau
open Profile (levels levels_add levels_mul levels_mono levels_const loss drops
  columns line line_mul line_mono)
noncomputable section

variable {u v : Int → Nat} {k j M H n : Nat} {l x : Int}

private theorem heights (r H : Nat) (u v : Int → Nat) (x : Int) :
    levels H (fun a => loss r u v a x) ≤ (r+1)*drops u v x := by
  by_cases he : v x < u x
  · rw [drops,ite_eq_left he,Nat.mul_one]
    suffices hh : levels H (fun a => loss r u v a x) ≤ min H (u x)+(r+1)-u x by omega
    induction H with
    | zero => simp [levels]
    | succ H ih => rw [levels,loss];split <;> omega
  · rw [drops,ite_eq_right he,Nat.mul_zero,←Nat.mul_zero H,←levels_const]
    apply levels_mono
    intro a _ _
    unfold loss
    split <;> omega

theorem Face.fee_bound (f : Face u v k M) (j H : Nat) (x : Int) :
    levels H (fun a => fee u v M j a x) ≤
      (clip j (u x-v x)+5)*(2^M*drops u v x) := by
  unfold fee
  rw [levels_add,levels_mul,show clip j (u x-v x)+5 = clip j (u x-v x)+1+4 by omega,
    Nat.add_mul]
  apply Nat.add_le_add
  · rw [Nat.mul_left_comm (clip _ _+1) (2^M)]
    exact Nat.mul_le_mul_left _ (heights _ _ _ _ _)
  · rw [←Nat.mul_assoc,Nat.mul_comm 4]
    exact Rate.price (f.bound _) _ _ _ _

private theorem next {B C d j : Nat} (h : C+bank j d*B≤16*span j*B) {Y : Nat}
    (hy : Y≤(clip (j+1) d+5)*B) :
    2^(j+1)*C+2^j*Y+bank (j+1) d*B ≤ 16*span (j+1)*B := by
  have hh := Nat.mul_le_mul_left (2^(j+1)) h
  have hu := Nat.mul_le_mul_left (2^j) hy
  have ht := Nat.mul_le_mul_right B (recharge j d)
  rw [Nat.add_mul,Nat.mul_assoc (2^j),Nat.mul_assoc (2^(j+1))] at ht
  rw [Nat.mul_add] at hh
  rw [step_span,show 16*(2^(j+1)*span j)*B=2^(j+1)*(16*span j*B) by ac_rfl]
  omega

theorem Face.paid (f : Face u v k M) (j H : Nat) (x : Int) :
    levels H (fun a => debt u v M j a x) + bank j (u x-v x) * (2^M*drops u v x) ≤
      16*span j * (2^M*drops u v x) := by
  induction j with
  | zero =>
    have ht := Nat.mul_le_mul_right (2^M*drops u v x) (first_bank (u x-v x))
    rw [Nat.add_mul] at ht
    simp only [debt]
    have := f.fee_bound 0 H x
    omega
  | succ j ih =>
    simp only [debt]
    rw [levels_add,levels_mul,levels_mul]
    exact next ih (f.fee_bound _ _ _)

theorem Face.budget (f : Face u v k M) (hl : u (l-1)=0) (hr : u (l+n)=0) :
    potential l n H k u ≤ potential l n H k v + 16*span k*line l n (drops u v) := by
  have he := levels_mono (h:=H)
    (f:=fun a => 2^M*line l n (award k u a))
    (g:=fun a => 2^M*line l n (award k v a) + line l n (debt u v M k a))
    (fun a ha _ => f.transfer (by omega) (by omega))
  rw [levels_mul,levels_add,levels_mul,columns l n H (debt u v M k)] at he
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=M))
  rw [Nat.mul_add,Nat.mul_left_comm (2^M) (16*span k),←line_mul,←line_mul]
  apply Nat.le_trans he
  apply Nat.add_le_add_left
  apply line_mono
  intro z _ _
  exact Nat.le_trans (Nat.le_add_right _ _) (f.paid _ _ _)

end
end LangtonsAnt.RangePower.Surge.Plateau
