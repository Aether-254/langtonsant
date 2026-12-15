import SurgeTransfer

/-!
# A linear multiscale budget

At scale j the extra loss is at most 2^j times the preceding width
plus a fixed slack. The slack is paid by an induction reserve, not by
multiplying it by the number of levels.
-/

namespace LangtonsAnt.RangePower.Surge
open Profile (line line_mul line_mono line_low line_zero levels levels_add
  levels_mul levels_mono levels_const columns high drops)
noncomputable section

def allowance (J C k : Nat) := k + 2*(J+C+1)

def potential (l : Int) (n H k : Nat) (u : Int → Nat) :=
  levels H (fun a => line l n (award k u a))

variable {u v : Int → Nat} {k J C D H a n j : Nat} {l x : Int}

private theorem units {S E w R j A X : Nat}
    (hs : S+A*X ≤ (j+2*A)*w*X) (he : E≤(w+A)*X) (hr : 0<R) :
    R*2*S + R*E + A*X ≤ (j+1+2*A)*(R*2*w)*X := by
  have hn := Nat.mul_le_mul_left R hs
  have hf := Nat.mul_le_mul_left R he
  have hh := Nat.le_mul_of_pos_left (A*X) hr
  rw [Nat.mul_add] at hn
  rw [Nat.add_mul,Nat.mul_add] at hf
  rw [show j+1+2*A = j+2*A+1 by omega,Nat.succ_mul,Nat.add_mul,
    show (j+2*A)*(R*2*w)*X = 2*(R*((j+2*A)*w*X)) by ac_rfl,
    show R*2*w*X = 2*(R*(w*X)) by ac_rfl,
    show R*2*S = 2*(R*S) by ac_rfl]
  omega

theorem Permit.debt_bound (P : Permit u v k J C D H) (hj : j≤k) (x : Int) :
    levels H (fun a => P.debt j a x) + (J+C+1)*(D*drops u v x) ≤
      allowance J C j * span j * (D*drops u v x) := by
  induction j with
  | zero =>
    have ht := P.fee_bound hj x
    simp only [radius,Nat.zero_add] at ht
    change levels H (fun a => P.fee 0 a x) + _ ≤ _
    simp only [allowance,Nat.zero_add,show span 0 = 1 by rfl,Nat.mul_one,Nat.mul_assoc]
    omega
  | succ j ih =>
    simp only [Permit.debt]
    rw [levels_add,levels_mul,levels_mul,step_span,Nat.pow_succ]
    exact units (ih (by omega)) (P.fee_bound hj x) (Nat.pow_pos (by decide))

theorem Permit.cost (P : Permit u v k J C D H) (hd : 0<D)
    (hl : u (l-1)=0) (hr : u (l+n)=0) :
    potential l n H k u ≤ potential l n H k v +
      allowance J C k * span k * line l n (drops u v) := by
  have he := levels_mono (h:=H)
    (f:=fun a => D*line l n (award k u a))
    (g:=fun a => D*line l n (award k v a) + line l n (P.debt k a))
    (fun a ha _ => P.transfer (by omega) (by omega))
  rw [levels_mul,levels_add,levels_mul,columns l n H (P.debt k)] at he
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [Nat.mul_add,Nat.mul_left_comm D (allowance _ _ _ * _),←line_mul,←line_mul]
  apply Nat.le_trans he
  apply Nat.add_le_add_left
  apply line_mono
  intro z _ _
  exact Nat.le_trans (Nat.le_add_right _ _) (P.debt_bound (Nat.le_refl _) z)

theorem initial {p : Int} (hp : l≤p) (he : p+span k ≤ l+n) (hl : u (l-1)=0)
    (hot : H+span k ≤ u p) (slope : ∀ x z, u x ≤ u z+(x-z).natAbs) :
    H * prize k ≤ potential l n H k u := by
  unfold potential
  rw [←levels_const]
  apply levels_mono
  intro a ha hh
  apply filled k (by omega)
  apply line_low (p:=p) _ hp he
  intro z hz hz'
  have := slope p z
  rw [high,ite_eq_left (by omega)];omega

theorem terminal (h : ∀ x : Int, l ≤ x → x < l+n → u x=0) (H k : Nat) :
    potential l n H k u = 0 := by
  unfold potential
  induction H with
  | zero => rfl
  | succ H ih =>
    rw [levels,ih,line_zero (by
      intro x hx he;have := h x hx he;exact absent (by omega) _)]

end
end LangtonsAnt.RangePower.Surge
