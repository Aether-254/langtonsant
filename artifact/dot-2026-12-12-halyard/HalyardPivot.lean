import GaffProw

/-!
# The original point as closing pivot

The launch touched (−1,1) at index six. Relative to an
endpoint with displacement (1,1), that site is A₂. An approach
from above would give incompatible exposures of this single site.
-/
namespace LangtonsAnt.Pigment.Halyard
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem pivot (z : Span f r t u o p) (l : u=t+(i+2)+2) (h : 6<i)
    (m : (run (viewed f.toState t r o) 6).pos=(-1,1))
    (x : (run (viewed f.toState t r o) (i+2)).pos=(0,0)) :
    (run (viewed f.toState t r o) (i+1)).board (-1,0)=false := by
  obtain ⟨a,v⟩ := Spar.anchor z l
  have b : place r (place r o (1,1)) (-1,-1)=place r p (-1,-1) :=
    (chain r o (p:=(0,0)) (v:=(1,1)) (q:=(-1,-1)) rfl).symm.trans
      ((step_back x).symm.trans v)
  have c : place r o (1,1)=p := by
    simp only [place,addPoint,Prod.mk.injEq] at b
    apply Prod.ext <;> simp only [place,addPoint] <;> omega
  have bridge : place r o (-1,1)=place r p (A 2) := by rw [←c];exact chain _ _ rfl
  apply Bool.eq_false_iff.mpr
  intro y
  have w : (run (viewed f.toState t r o) i).pos=(-1,1) :=
    (Spar.upper (s:=viewed f.toState t r o) (i:=i) (x:=0) (y:=0) ⟨x,a.face⟩ y).1
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  have d := e.two.mpr ⟨t+i,by omega,(Inlet.here ..).mp ((step_back w).trans bridge)⟩
  have g := e.five.mpr ⟨t+6,by omega,(Inlet.here ..).mp ((step_back m).trans bridge)⟩
  omega

#print axioms pivot
end LangtonsAnt.Pigment.Halyard
