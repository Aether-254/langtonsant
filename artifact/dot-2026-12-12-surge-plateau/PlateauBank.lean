import PlateauShelf

/-!
# A fixed per-column budget at every height

Let d be the vertical drop. A disappearing first term can only
charge min(d, radius + slack) levels below the top. If d exceeds
twice the scale width, even those charges vanish. Holding back a
reserve of d at large scales, and four widths at small scales,
pays for the one transition between regimes.
-/

namespace LangtonsAnt.RangePower.Surge.Plateau
open Rate (slack)

def clip (j d : Nat) :=
  if d≤2*span j then min d (radius j + slack j) else 0

def stake (j d : Nat) := if d≤2*span j then d else 4*span j

def bank (j d : Nat) := j+7+stake j d

theorem first_bank (d : Nat) : bank 0 d + (clip 0 d+5) ≤ 16 * span 0 := by
  unfold bank stake clip
  simp only [radius,slack,show span 0=1 by rfl]
  split <;> omega

private theorem reserve_step (j d : Nat) :
    stake (j+1) d + 2^j*clip (j+1) d ≤
      2^(j+1)*stake j d + 2^j*(j+1) := by
  have hr := Nat.pow_pos (n:=j) (by decide : 0<2)
  have hs : span j ≤ span (j+1) := span_mono (Nat.le_succ j)
  unfold stake clip
  by_cases hh : d≤2*span j
  · have hu : d≤2*span (j+1) := by omega
    rw [ite_eq_left hh,ite_eq_left hu,ite_eq_left hu,Nat.pow_succ,Nat.mul_right_comm]
    have hl := Nat.mul_le_mul_left (2^j) (Nat.min_le_left d (radius (j+1)+slack (j+1)))
    have ht := Nat.le_mul_of_pos_left d hr
    omega
  rw [ite_eq_right hh]
  by_cases he : d≤2*span (j+1)
  · rw [ite_eq_left he,ite_eq_left he]
    have hl := Nat.mul_le_mul_left (2^j)
      (show min d (radius (j+1)+slack (j+1)) ≤ span j+(j+1) by
        simp only [radius,slack];omega)
    rw [Nat.mul_add] at hl
    rw [step_span,Nat.pow_succ,Nat.mul_right_comm] at he
    rw [Nat.pow_succ,Nat.mul_left_comm (2^j*2) 4,Nat.mul_right_comm]
    omega
  rw [ite_eq_right he,ite_eq_right he,step_span,Nat.mul_left_comm (2^(j+1)) 4]
  omega

theorem recharge (j d : Nat) :
    bank (j+1) d + 2^j*(clip (j+1) d+5) ≤ 2^(j+1)*bank j d := by
  have hh := reserve_step j d
  have hu := Nat.le_mul_of_pos_left (j+8) (Nat.pow_pos (n:=j) (by decide : 0<2))
  rw [Nat.mul_add] at hu
  rw [Nat.mul_add (2^j)] at hh
  unfold bank
  rw [Nat.mul_add (2^j),Nat.mul_add (2^(j+1)),Nat.mul_add (2^(j+1)) j,
    Nat.pow_succ,Nat.mul_right_comm (2^j) 2 j,Nat.mul_right_comm (2^j) 2 (stake j d)]
  rw [Nat.pow_succ,Nat.mul_right_comm (2^j) 2 (stake j d)] at hh
  omega

end LangtonsAnt.RangePower.Surge.Plateau
