import PatchCloud

/-!
# A triangular scale ladder

A scale j unit is worth 2^j times its saturation length. Successive
saturation lengths now have ratio 2^(j+1), not 4^(j+1). The second
copy of each old saturation cap pays for the whole new term.
-/

namespace LangtonsAnt.RangePower.Surge
open Profile (line first high first_lower first_full first_cold line_add line_mul)
noncomputable section

def tri (j : Nat) := j*(j+1)/2

def span (j : Nat) := 2^tri j

def radius : Nat → Nat
  | 0 => 0
  | j+1 => span j

def prize (j : Nat) := 2^j * span j

def award : Nat → (Int → Nat) → Nat → Int → Nat
  | 0,u,a,x => first 1 u a x
  | j+1,u,a,x => 2^(j+1)*award j u a x + 2^j*first (span (j+1)) u a x

theorem tri_succ (j : Nat) : tri (j+1) = j+1 + tri j := by
  unfold tri
  rw [Nat.mul_succ (j+1),Nat.succ_mul j]
  omega

theorem step_span (j : Nat) : span (j+1) = 2^(j+1)*span j := by
  rw [span,tri_succ,Nat.pow_add];rfl

theorem span_pos (j : Nat) : 0<span j := Nat.pow_pos (by decide)

theorem span_mono {i j : Nat} (h : i≤j) : span i ≤ span j := by
  unfold span tri
  exact Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.mul_le_mul h (by omega)))

theorem halve (j : Nat) : 2^j * span (j+1) = 2^(j+1)*prize j := by
  rw [step_span,prize,Nat.mul_left_comm]

theorem twice (j : Nat) : prize (j+1) = 2^(j+1)*(prize j + prize j) := by
  rw [Nat.mul_add,←halve,prize,Nat.pow_succ,Nat.mul_right_comm]
  omega

theorem payout (j : Nat) : prize (j+1) = 2^(j+1)*prize j + 2^j*span (j+1) := by
  rw [twice,Nat.mul_add,halve]

variable {u v : Int → Nat} {a n : Nat} {l x : Int}

theorem absent (hc : u x<a) (j : Nat) : award j u a x=0 := by
  induction j with
  | zero => exact first_cold hc _
  | succ j ih => simp [award,ih,first_cold hc]

theorem expand (l : Int) (n j : Nat) (u : Int → Nat) (a : Nat) :
    line l n (award (j+1) u a) =
      2^(j+1)*line l n (award j u a) + 2^j*line l n (first (span (j+1)) u a) := by
  change line l n (fun x => 2^(j+1)*award j u a x + 2^j*first (span (j+1)) u a x) = _
  rw [line_add,line_mul,line_mul]

theorem ceiling (j : Nat) (hh : ∀ x : Int, l≤x → x<l+n → a≤u x) :
    line l n (award j u a) ≤ prize j := by
  induction j with
  | zero => exact first_full 1 hh
  | succ j ih =>
    rw [expand,payout]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih)
      (Nat.mul_le_mul_left _ (first_full _ hh))

theorem filled (j : Nat) (hl : u (l-1)<a) (hh : span j ≤ line l n (high u a)) :
    prize j ≤ line l n (award j u a) := by
  induction j with
  | zero =>
    have hb := first_lower (span 0) n hl
    rwa [Nat.min_eq_left hh] at hb
  | succ j ih =>
    have hb := first_lower (span (j+1)) n hl
    rw [Nat.min_eq_left hh] at hb
    rw [expand,payout]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (ih (Nat.le_trans (span_mono (Nat.le_succ _)) hh)))
      (Nat.mul_le_mul_left _ hb)

end
end LangtonsAnt.RangePower.Surge
