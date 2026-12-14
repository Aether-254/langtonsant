import TwinChecked
import TwinGeometry

/-!
# Unconditional charges for the two separate wall prefixes

These statements have no dependency on short-period classification.
Their two windows need not be disjoint unless a paired bound is used.
-/
namespace LangtonsAnt.RankPorts.TwinWall

variable {P : Nat} {r : Nat → Bool}

theorem upper_nine (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 9 ≤ layerWidth P r) : 32 ≤ charge P r true 9 :=
  upper_nine_of_check upper_checked h hd hw

theorem lower_nine (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 9 ≤ layerWidth P r) : 37 ≤ charge P r false 9 :=
  lower_nine_of_check lower_checked h hd hw

theorem opposite_ends (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    {d : Nat} (hw : (d:Int)+9 ≤ layerWidth P r) (ho : d%2=1) :
    2*(charge P r true d+37) ≤ P ∧ 2*(charge P r false d+32) ≤ P := by
  have h₁ := paired_budget h hd (d:=d) (n:=9) (by omega)
  have h₂ := paired_budget h hd (d:=9) (n:=d) (by omega)
  have := upper_nine h hd (by omega)
  have := lower_nine h hd (by omega)
  omega

theorem seven_cut_cap (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 16 ≤ layerWidth P r) :
    2*(charge P r true 7+37) ≤ P ∧ 2*(charge P r false 7+32) ≤ P :=
  opposite_ends h hd (by omega) (by decide)

end LangtonsAnt.RankPorts.TwinWall
