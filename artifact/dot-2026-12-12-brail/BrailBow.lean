import DavitThree

/-!
# The step-22 lower approach at the end of a 26-gap

The already certified outgoing count forces a north
predecessor at relative step 23. This determines the step-22
position, even before any further successor is assumed.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Bow (s : State) (x : Int) : Prop extends Dock s x where
  low : (run s 22).pos=(x-1,-x-1)

theorem gate (e : Fresh s (i+1)) (h : histogram s (i+1) 2=3) :
    (run s i).pos=(-2,-2) := by
  have v : (run s (i+1)).dir=.north := by
    rcases e.cases_center with ⟨b,_⟩|⟨_,_,w⟩
    · exact b
    unfold histogram at h;omega
  have y := move_into s i
  rw [v,e.back_three.1] at y
  simp only [move,Prod.mk.injEq] at y
  apply Prod.ext <;> simp only <;> omega

theorem bow (z : Span f r t u o p) (l : u=t+26)
    (a : Dock (viewed f.toState t r o) x) :
    Bow (viewed f.toState t r o) x := by
  have h := outgoing z l
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  have w : n=t+22+1 := by omega
  subst n
  rw [Ready,normalized] at h
  refine ⟨a,?_⟩
  rw [localize (j:=22) (t:=t) (Davit.exit z l a) (gate e h) rfl]
  apply Prod.ext <;> simp only [addPoint] <;> omega


#print axioms gate
#print axioms bow
end LangtonsAnt.Pigment.Brail
