import ShoalEdge
import SwellDensity
import SwellLocks
import CyanCertified
import Exact136UpperPhysical

/-! # Certified contact criteria and the sharp 28/5 support line -/
namespace LangtonsAnt.RankPorts.TwinWall.Shoal
open Swell
variable {A B C : Int} {P : Nat} {r : Nat → Bool}

theorem third_clear : ¬Hit 3 := by
  intro hh
  obtain ⟨w,h,hd,hw⟩ := hit_three.mp hh
  exact Paired136CutBudget.no_consistent_width_sixteen_136 h hd hw

theorem physical_third_clear : ¬PhysicalHit 3 :=
  mt physical_hit.mp third_clear

theorem optimal (ha : 0≤A) (hs : 5*A≤28*B) :
    Bound A B C ↔ C≤104*B-10*A :=
  up_to_fifth third_clear Sunset.checked Cyan.checked ha hs

theorem physical_optimal (ha : 0≤A) (hs : 5*A≤28*B) :
    Difference A B C ↔ C≤104*B-10*A :=
  physical_up_to_fifth third_clear Sunset.checked Cyan.checked ha hs

theorem equality_case (ha : 0≤A) (hb : 0<B) (hs : 5*A≤28*B)
    (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (he : A*layerWidth P r+(104*B-10*A)=B*(P:Int)) :
    P=104 ∨ (5*A=28*B ∧ P=160 ∧ layerWidth P r=20) :=
  edge third_clear Sunset.checked Cyan.checked ha hb hs h hd he

theorem finite_test (ha : 0≤A) (hb : 0<B) (hs : A<6*B) :
    Bound A B C ↔ C≤base A B ∧
      ∀ n : Nat, 5≤n → (n:Int)<2*B → (6*B-A)*(n:Int)<2*B → Hit n → C≤contact A B n :=
  threshold third_clear Sunset.checked Cyan.checked ha hb hs

theorem next_test : Bound 17 3 142 ↔ ¬Hit 5 :=
  test_five third_clear Sunset.checked Cyan.checked

theorem congestion (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    {k : Nat} (he : layerWidth P r=20+2*(k:Int)) :
    6*layerWidth P r+40+2*(excess (load P r) k:Int) ≤ (P:Int) ∧
    2*crowded (load P r) k ≤ excess (load P r) k :=
  density Sunset.checked h hd he

theorem contact_twenty (w : Word) (hp : w.P=160) (hw : w.span=20) :
    w.mass false 9=40 ∧ w.mass true 9=36 ∧ w.mass true 11=40 ∧
      OddTransit.Wall.visits w.P w.read (topLayer w.P w.read-10)=4 :=
  at_twenty w Sunset.checked Cyan.checked ⟨by omega,by omega⟩ hw

end LangtonsAnt.RankPorts.TwinWall.Shoal
