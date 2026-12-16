import MastPivot
import TernPair

/-!
# The last pivot of an arbitrary gap

The critical time j is two steps before the next first east
record. An earlier visit to exactly that position occurred at
least eight steps before j. In particular, the horizontal clock
restricts the pivot parity independently of the incoming history.
-/
namespace LangtonsAnt.Pigment.Spar
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

structure Anchor (s : State) (j : Nat) : Prop where
  level : weight (run s j).pos=0
  hit : ∃ i, i+8≤j ∧ (run s i).pos=(run s j).pos
  face : (run s j).dir=.east
  residue : (2*(run s j).pos.1)%4=(j:Int)%4

theorem anchor (z : Span f r t u o p) (l : u=t+j+2) :
    Anchor (viewed f.toState t r o) j ∧ (run f.toState (t+j)).pos=place r p (-1,-1) := by
  obtain ⟨n,h,e⟩ := fresh z.last z.high.high
  have g : t+j=n+1 := by omega
  have v : (run f.toState (t+j)).pos=place r p (-1,-1) := by
    rw [Inlet.here,g];exact e.back_two.1
  have d : (run (viewed f.toState t r o) j).dir=.east := by
    have b := e.back_two.2
    rw [normalize_run] at b
    rw [viewed,←run_add,g,normalize_run];exact b
  refine ⟨⟨?_,?_,d,?_⟩,v⟩
  · have x := Inlet.offset r o f.toState (t+j)
    rw [v,Bight.shifted,z.rise,show weight (-1,-1)= -2 by rfl] at x
    rw [viewed,←run_add]
    omega
  · obtain ⟨i,b,k,_,m⟩ := Mast.credit z
    refine ⟨i-t,by omega,?_⟩
    rw [viewed,←run_add,←run_add,show t+(i-t)=i by omega,show t+j=u-2 by omega]
    exact Buoy.place_inj ((Inlet.position r o f.toState i).symm.trans
      (m.trans (Inlet.position r o f.toState (u-2))))
  have x := Mast.clock (viewed f.toState t r o) j
  have y := z.first.first.zero
  have h₁ : (viewed f.toState t r o).pos=(0,0) := y.atP
  have h₂ : (viewed f.toState t r o).dir=.east := y.face
  rw [Mast.tick,Mast.tick,d,h₁,h₂] at x
  simp only at x
  omega

theorem Anchor.perch (a : Anchor s j) (m : Tern.Trace s k) (v : j<k+8) :
    Tern.Perch (run s j).pos := by
  obtain ⟨i,b,h⟩ := a.hit
  rw [←h]
  exact m i (by omega) (h.symm ▸ a.level)

#print axioms anchor
#print axioms Anchor.perch
end LangtonsAnt.Pigment.Spar
