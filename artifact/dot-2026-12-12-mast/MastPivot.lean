import MastTick
import RudderBranch

/-!
# Pivot visits in a gap of 22

Entry credit supplies an earlier pivot strictly before the final
one. Each such visit is at least ten updates before the new record,
and the local time of a credit in a 22-gap is 0, 4, 8 or 12.
-/
namespace LangtonsAnt.Pigment.Mast
open Inlet Sluice Tack
open Buoy (place)
set_option maxHeartbeats 720000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point}
  {i n t u : Nat}

theorem every (e : Fresh s n) (x : (run s i).pos=A 1) (h : i<n+1) :
    i+10≤n+3 := by
  have v := Wake.earlier e x h
  have y := equal (x.trans (show (run s (n+1)).pos=A 1 from e.back_two.1).symm)
  omega

structure Anchor (s : State) : Prop where
  level : weight (run s 20).pos=0
  hit : ∃ j, j≤12 ∧ (run s j).pos=(run s 20).pos
  face : (run s 20).dir=.east

theorem anchor (z : Span f r t u o p) (l : u=t+22) :
    Anchor (viewed f.toState t r o) ∧ (run f.toState (t+20)).pos=place r p (-1,-1) := by
  obtain ⟨n,h,e⟩ := fresh z.last z.high.high
  have g : t+20=n+1 := by omega
  have v : (run f.toState (t+20)).pos=place r p (-1,-1) := by
    rw [Inlet.here,g];exact e.back_two.1
  refine ⟨⟨?_,?_,?_⟩,v⟩
  · have x := Inlet.offset r o f.toState (t+20)
    rw [v,Bight.shifted,z.rise,show weight (-1,-1)= -2 by rfl] at x
    rw [viewed,←run_add]
    omega
  · obtain ⟨i,b,k,_,m⟩ := credit z
    refine ⟨i-t,by omega,?_⟩
    rw [viewed,←run_add,←run_add,show t+(i-t)=i by omega,show t+20=u-2 by omega]
    exact Buoy.place_inj ((Inlet.position r o f.toState i).symm.trans
      (m.trans (Inlet.position r o f.toState (u-2))))
  have d := e.back_two.2
  rw [normalize_run] at d
  rw [viewed,←run_add,g,normalize_run]
  exact d

theorem launch (z : Span f r t u o p) (l : u=t+22) :
    profile f.toState t r o 2=2 ∧ ¬Wake.Switch (viewed f.toState t r o) := by
  have h : profile f.toState t r o 2=2 := by
    rcases Wake.cases_of_high z.first with x|x|x
    · exact x
    · rcases Rudder.gaps z x with ⟨_,k⟩|⟨_,k⟩|⟨_,k⟩ <;> omega
    have y := (Yard.exact_ten z x).1;omega
  rcases Wake.gaps z h with ⟨_,k,_⟩|⟨y,_⟩
  · omega
  exact ⟨h,y⟩

#print axioms every
#print axioms anchor
#print axioms launch
end LangtonsAnt.Pigment.Mast
