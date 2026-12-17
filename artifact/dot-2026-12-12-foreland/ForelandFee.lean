import ForelandJump

/-!
# Paying for a new high without spending the renewed allowance

The return to a low contact pays one extra unit per level on
the old peak. Going back up pays its old additive allowance
when the peak was large. A late contact itself pays instead
when the peak was small.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

theorem upgrade {A D : Int} (q : (a:Int)*A≤(k:Int)+C)
    (d : (k:Int)+A≤i) (w : D≤A) :
    ((a+1:Nat):Int)*D≤(i:Int)+C := by
  have b := Int.mul_le_mul_of_nonneg_left w (Int.natCast_nonneg a)
  rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
  omega

theorem advance_fee {A : Int} (q : (a:Int)*A≤(k:Int)+C)
    (d : (k:Int)+A≤i) (b : a*(C+a)≤i) (u : (i:Int)+A+1≤j) :
    ((a+1:Nat):Int)*(A+1)≤(j:Int) := by
  rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
  by_cases large : (C:Int)+a≤A
  · rw [Int.mul_add,Int.mul_one]
    omega
  have m := Int.mul_le_mul_of_nonneg_left
    (show A+1≤((C+a:Nat):Int) by omega) (Int.natCast_nonneg a)
  rw [←Int.natCast_mul] at m
  omega

theorem Local.pay {K : Nat → Nat} (w : Local F L K)
    (v : a≤L) (e : Early s N B) (l : K B≤C) :
    (a:Int)*(height F s N-F s.pos)≤(N:Int)+C := by
  by_cases d : height F s N-F s.pos≤0
  · have h := scale a d;omega
  have y := Int.mul_le_mul_of_nonneg_right
    (show (a:Int)≤L by omega) (show 0≤height F s N-F s.pos by omega)
  have b := w _ _ _ e
  omega

#print axioms upgrade
#print axioms advance_fee
#print axioms Local.pay
end LangtonsAnt.Foreland
