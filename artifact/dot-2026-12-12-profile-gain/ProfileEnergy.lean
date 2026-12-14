import ProfileDrop

/-!
# The multiscale potential

At level a, the preceding scales fund a deep split. A shallow loss is
charged directly to a site where the vertical profile changes. For any
one site the charges over all scales and levels cost at most twice the
largest width, while a full run carries 2^k times that width.
-/

namespace LangtonsAnt.RangePower.Profile
noncomputable section
open scoped Classical

private theorem loss_levels (R H : Nat) (u v : Int → Nat) (x : Int) :
    levels H (fun a => loss R u v a x) ≤ R+1 := by
  suffices aux : levels H (fun a => loss R u v a x) ≤ min H (u x)+(R+1)-u x by omega
  induction H with
  | zero => simp [levels]
  | succ H ih =>
    rw [levels,loss]
    split <;> omega

private def budget : Nat → Nat
  | 0 => 1
  | k+1 => factor k * budget k + 2^k * (width k+1)

private theorem debt_bound (k H : Nat) (u v : Int → Nat) (x : Int) :
    levels H (fun a => debt k u v a x) ≤ budget k := by
  induction k with
  | zero => exact loss_levels 0 H u v x
  | succ k ih =>
    simp only [debt,budget]
    rw [levels_add,levels_mul,levels_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih)
      (Nat.mul_le_mul_left _ (loss_levels _ _ _ _ _))

private theorem algebra (A B D F : Nat) (h : A*B+D ≤ 2*(A*D))
    (hD : 0<D) (hF : F = A*A*4) :
    (A*2)*(F*B+A*(D+1)) + F*D ≤ 2*((A*2)*(F*D)) := by
  have h₁ := Nat.mul_le_mul_left (2*F) h
  rw [Nat.mul_add,Nat.mul_assoc 2 F D,Nat.mul_left_comm (2*F) 2] at h₁
  have h₂ : A*2*(A*(D+1)) ≤ F*D := by
    calc
      _ ≤ A*2*(A*(2*D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = F*D := by rw [hF,show (4:Nat)=2*2 by decide];ac_rfl
  rw [Nat.mul_add, show A*2*(F*B)=2*F*(A*B) by ac_rfl,
    show A*2*(F*D)=2*F*(A*D) by ac_rfl]
  omega

private theorem budget_ind (k : Nat) :
    2^k * budget k + width k ≤ 2 * (2^k * width k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [budget,width,Nat.pow_succ]
    apply algebra _ _ _ _ ih (width_pos k)
    unfold factor
    rw [Nat.pow_succ,show (4:Nat)^k = 2^k*2^k by
      rw [←Nat.pow_add,show k+k=2*k by omega,Nat.pow_mul]]

private theorem budget_le (k : Nat) : budget k ≤ 2*width k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=k))
  have := budget_ind k
  rw [Nat.mul_left_comm (2^k) 2]
  omega

def drops (u v : Int → Nat) (x : Int) := if v x < u x then 1 else 0

private theorem debt_free (k : Nat) {a : Nat} {u v : Int → Nat} {x : Int}
    (h : u x ≤ v x) : debt k u v a x=0 := by
  have hl (R : Nat) : loss R u v a x = 0 := by unfold loss;split <;> omega
  induction k with
  | zero => exact hl 0
  | succ k ih => rw [debt,ih,hl];simp

theorem debt_levels (k H : Nat) (u v : Int → Nat) (x : Int) :
    levels H (fun a => debt k u v a x) ≤ 2*width k * drops u v x := by
  unfold drops
  split
  · rw [Nat.mul_one]
    exact Nat.le_trans (debt_bound _ _ _ _ _) (budget_le k)
  · rename_i h
    have hh (a : Nat) := debt_free k (a:=a) (u:=u) (v:=v) (x:=x) (by omega)
    simp only [hh,levels_const,Nat.mul_zero,Nat.le_refl]

def potential (l : Int) (n H k : Nat) (u : Int → Nat) :=
  levels H (fun a => line l n (credit k u a))

variable {l : Int} {n H k : Nat} {u v : Int → Nat}

theorem cost (h : Fall u v) (hl : u (l-1)=0) (hr : u (l+n)=0) (H k : Nat) :
    potential l n H k u ≤ potential l n H k v + 2*width k * line l n (drops u v) := by
  have hu := levels_mono (h:=H)
    (f:=fun a => line l n (credit k u a))
    (g:=fun a => line l n (credit k v a) + line l n (debt k u v a))
    (fun a ha _ => transfer h (by omega : u (l-1)<a) (by omega : u (l+n)<a) k)
  rw [levels_add,columns l n H (debt k u v)] at hu
  apply Nat.le_trans hu
  apply Nat.add_le_add_left
  rw [←line_mul]
  exact line_mono (fun x _ _ => debt_levels k H u v x)

theorem initial {p : Int} (hp : l≤p) (he : p+width k ≤ l+n) (hl : u (l-1)=0)
    (hot : H+width k ≤ u p) (slope : ∀ x z, u x ≤ u z+(x-z).natAbs) :
    H * cap k ≤ potential l n H k u := by
  unfold potential
  rw [← levels_const]
  apply levels_mono
  intro a ha hh
  apply credit_large k (by omega)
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
      intro x hx he;have := h x hx he;exact credit_cold (by omega) _)]

end
end LangtonsAnt.RangePower.Profile
