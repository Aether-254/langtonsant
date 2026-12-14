import CurrentFlow

/-!
# Horizontal and clock currents

Write B(t) for the one-way traffic from t to t+1, and k for the
horizontal component of a translation parallel to (1,−1).
For the horizontal weight x the current increment is ±B(t) modulo
k. For the periodic clock k·i−P·x the increment is (2k∓P)B(t)
exactly. The upper signs are for t even.
-/
namespace LangtonsAnt.OddTransit.Current
open TwoCellDiagonal Light
variable {P : Nat} {r : Nat → Bool} {t : Int}

def x (r : Nat → Bool) (i : Nat) := (wordPos r i).1
def shift (t : Int) : Int := if t%2=0 then 1 else -1

theorem stride_sum (t : Int) : stride t true + stride (t+1) false = shift t := by
  simp [stride,shift]
  repeat' first | split | omega

private theorem x_stride {s : Bool} (i : Nat) (hi : i ∈ port P r t (beta r) s) :
    (wordDrift P r).1 ∣ x r (nextPhase P i) - x r i - stride t s := by
  obtain ⟨hi,hs⟩ := stride_step hi
  rw [← hs]
  exact lane_step hi r

theorem x_step (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0) (t : Int) :
    (wordDrift P r).1 ∣ net P r (t+1) (x r) - net P r t (x r) - (up P r t:Int)*shift t := by
  rw [← stride_sum]
  exact step h hz (x_stride (t:=t)) (x_stride (t:=t+1))

private theorem clock_stride {s : Bool} (i : Nat) (hi : i ∈ port P r t (beta r) s) :
    (0:Int) ∣ score P r (nextPhase P i) - score P r i -
      ((wordDrift P r).1 - stride t s * (P:Int)) := by
  obtain ⟨hi,hs⟩ := stride_step hi
  rw [score_step hi,hs]
  simp
  omega

theorem clock_step (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0) (t : Int) :
    net P r (t+1) (score P r) = net P r t (score P r) +
      (up P r t:Int)*(2*(wordDrift P r).1 - shift t * (P:Int)) := by
  have hr := step h hz (clock_stride (t:=t)) (clock_stride (t:=t+1))
  rw [← stride_sum,Int.add_mul]
  have he : (wordDrift P r).1 - stride t true * (P:Int) +
      ((wordDrift P r).1 - stride (t+1) false * (P:Int)) =
      2*(wordDrift P r).1 - (stride t true * (P:Int) + stride (t+1) false * (P:Int)) := by omega
  rw [he] at hr
  simp only [Int.zero_dvd] at hr
  omega

theorem x_seam (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0) (ht : t%2=1) :
    (wordDrift P r).1 ∣ net P r (t+2) (x r) - net P r t (x r) +
      (up P r t:Int) - (up P r (t+1):Int) := by
  have he := Int.dvd_add (x_step h hz t) (x_step h hz (t+1))
  have hs : (t+1)%2=0 := by omega
  simp only [shift,ht,hs,↓reduceIte,Int.reduceEq,Int.mul_neg,Int.mul_one,
    show t+1+1=t+2 by omega] at he
  obtain ⟨j,hj⟩ := he
  exact ⟨j,by omega⟩

theorem clock_seam (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0) (ht : t%2=1) :
    net P r (t+2) (score P r) = net P r t (score P r) +
      (up P r t:Int)*(2*(wordDrift P r).1 + (P:Int)) +
      (up P r (t+1):Int)*(2*(wordDrift P r).1 - (P:Int)) := by
  have hs : (t+1)%2=0 := by omega
  rw [show t+2=t+1+1 by omega,clock_step h hz (t+1),clock_step h hz t]
  simp [shift,hs,ht]

end LangtonsAnt.OddTransit.Current
