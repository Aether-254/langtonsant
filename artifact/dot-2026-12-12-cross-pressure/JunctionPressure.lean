import JunctionHub

/-!
# Uniform pointwise pressure from cross leakage

All four arms can extend without bound. Exterior occupation counts
times, not distinct sites. Neither the state nor its support is
restricted.
-/

namespace LangtonsAnt.RangePower.Junction
open Mouth.Local (upper_row cost cost_lower)
noncomputable section

variable {s : State} {n W m k : Nat} {X Y : Int} {p : Point}

theorem arm (hp : ¬hub X Y W p) (hm : 0<m) :
    m*(visits s n p+1) ≤ 6*n + 2*(cost W m*(leaks X Y W s n+1)) := by
  obtain ⟨d,hd⟩ := side hp
  have ht := upper_row hm hd (spill X Y W d s n)
  have hh := Nat.mul_le_mul_left 6 (upper_le (cut X Y W d) (rotateState d s) n)
  rw [←rotate_visits s n d]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (visit_row _ _ _) _))
    (Nat.le_trans ht (Nat.add_le_add_right hh _))

theorem pressure (s : State) (n : Nat) (p : Point) (X Y : Int) (W : Nat) (hm : 0<m) :
    m*(visits s n p+8) ≤ 6*3^W*(2*n + cost W m*(leaks X Y W s n+1)) := by
  let C := cost W m*(leaks X Y W s n+1)
  let B := (6*n+2*C)/m
  have hb (q : Point) (hq : ¬hub X Y W q) : visits s n q ≤ B := by
    have ht := arm (s:=s) (n:=n) hq hm
    apply (Nat.le_div_iff_mul_le hm).mpr
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) ht
  have ho : 4*m ≤ C := by
    have hh := cost_lower W hm
    have := Nat.le_mul_of_pos_left m hm
    exact Nat.le_trans (by omega : 4*m ≤ cost W m)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hg : m*(B+4) ≤ 3*(2*n+C) := by
    have ht : m*B ≤ 6*n+2*C := Nat.mul_div_le _ _
    rw [Nat.mul_add,Nat.mul_comm m 4];omega
  apply Nat.le_trans (Nat.mul_le_mul_left m (global hb p))
  calc
    _ = 2*3^W*(m*(B+4)) := by ac_rfl
    _ ≤ 2*3^W*(3*(2*n+C)) := Nat.mul_le_mul_left _ hg
    _ = _ := by change _ = (2*3)*3^W*(2*n+C);ac_rfl

def price (W k : Nat) := cost W (18*3^W*k)

theorem comparison (s : State) (n : Nat) (p : Point) (X Y : Int) (W : Nat) (hk : 0<k) :
    3*(k*(visits s n p+8)) ≤ 2*n + price W k*(leaks X Y W s n+1) := by
  have ht := Nat.pow_pos (n:=W) (by decide : 0<3)
  have hm := Nat.mul_pos (Nat.mul_pos (by decide : 0<18) ht) hk
  have hu := pressure s n p X Y W hm
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<6) ht)
  rw [show 6*3^W*(3*(k*(visits s n p+8))) =
      18*3^W*k*(visits s n p+8) by rw [show (18:Nat)=6*3 by decide];ac_rfl]
  exact hu

theorem sparse (hk : 0<k) (h : price W k*(leaks X Y W s n+1)≤n) (p : Point) :
    k*(visits s n p+8) ≤ n := by
  have := comparison s n p X Y W hk
  omega

theorem forced (X Y : Int) (W : Nat) (hk : 0<k) (hp : n≤k*visits s n p) :
    n+24*k ≤ price W k*(leaks X Y W s n+1) := by
  have ht := comparison s n p X Y W hk
  rw [Nat.mul_add,Nat.mul_comm k 8] at ht
  omega

end
end LangtonsAnt.RangePower.Junction
