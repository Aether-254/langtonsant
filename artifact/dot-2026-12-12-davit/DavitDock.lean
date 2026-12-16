import DavitRemote

/-!
# The closing pivot and endpoint chart of a gap of 26

The variable x is the horizontal coordinate of the closing
pivot at local time 24. The new record at 26 is one east
and one north of the pivot, in the fixed chart.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Dock (s : State) (x : Int) : Prop extends Launch s where
  anchor : Spar.Anchor s 24
  atP : (run s 24).pos=(x,-x)

theorem Dock.pin (a : Dock s x) : Pin s 24 (x,-x) .east :=
  ⟨a.atP,a.anchor.face⟩

theorem dock (z : Span f r t u o p) (l : u=t+26) :
    ∃ x, Dock (viewed f.toState t r o) x := by
  have a := (Spar.anchor (j:=24) z l).1
  have v := a.level
  unfold weight at v
  refine ⟨(run (viewed f.toState t r o) 24).pos.1,launch z l,a,?_⟩
  apply Prod.ext <;> simp only <;> omega

theorem exit (z : Span f r t u o p) (l : u=t+26)
    (w : Dock (viewed f.toState t r o) x) : p=place r o (x+1,1-x) := by
  have a : (x,-x)=addPoint (x+1,1-x) (-1,-1) := by
    apply Prod.ext <;> simp only [addPoint] <;> omega
  have h : place r p (-1,-1)=place r (place r o (x+1,1-x)) (-1,-1) :=
    (Spar.anchor (j:=24) z l).2.symm.trans ((step_back w.atP).trans (chain _ _ a))
  simp only [place,addPoint,Prod.mk.injEq] at h
  apply Prod.ext <;> simp only [place,addPoint] <;> omega

theorem project (m : p=place r o (x+1,1-x)) (h : (run (normalize r p s) i).pos=q) :
    (run (normalize r o s) i).pos=addPoint (x+1,1-x) q := by
  rw [←here];rw [←here,m] at h
  exact h.trans (chain r o (v:=(x+1,1-x)) (q:=q) rfl).symm

theorem localize (m : p=place r o (x+1,1-x)) (h : (run (normalize r p s) i).pos=q)
    (l : i=t+j) : (run (viewed s t r o) j).pos=addPoint (x+1,1-x) q := by
  rw [viewed,←run_add,←l];exact project m h

#print axioms Dock.pin
#print axioms dock
#print axioms exit
#print axioms project
#print axioms localize
end LangtonsAnt.Pigment.Davit
