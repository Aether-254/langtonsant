import GaffProw

/-!
# The approach from (−5,3) cannot deliver an east step

If an earlier visit at index 27 had primed the lower cell,
its north approach and white turn would have left the ant
too far east to reach the proposed index-29 predecessor.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem Panel.left23 (a : Panel s) : (run s 23).pos≠(-5,2) := by
  intro e
  have h := a.height (i:=23) (by decide)
  rw [e] at h;exact absurd h (by decide)

theorem Panel.left27 (a : Panel s) (r : (run s 20).board (-5,2)=false)
    (p : (run s 29).pos=(-6,3)) : (run s 27).pos≠(-5,2) := by
  intro h
  have b : (run s 27).board (-5,2)=false := by
    refine (Spar.carry (k:=20) (by decide) h ?_).trans r
    intro j l m e
    have x := Mast.equal (e.trans h.symm)
    exact a.left23 (by rw [←show j=23 by omega];exact e)
  have z : Pin s 27 (-5,2) .north := by
    refine ⟨h,?_⟩
    have u := move_into s 26
    rw [show 26+1=27 by rfl,h] at u
    have x := a.reach.low26
    cases d : (run s 27).dir <;> rw [d] at u <;> simp only [move,Prod.mk.injEq] at u <;>
      first | rfl | omega
  have g : Pin s 28 (-4,2) .east := z.next b
  have y := move_into s 28
  rw [show 28+1=29 by rfl,p,g.atP] at y
  cases d : (run s 29).dir <;> rw [d] at y <;> exact absurd y (by decide)

theorem Panel.hook (a : Panel s) (r : (run s 20).board (-5,2)=false)
    (p : (run s 30).pos=(-5,3)) (z : Pin s 32 (-4,2) .east) : False := by
  have y := Boom.horizontal (i:=29) p (Boom.even a.reach.chart (by decide))
    (by rw [show (-5:Int)+1= -4 by decide];exact a.reach.up29)
  have j : Pin s 31 (-5,2) .south := y.next (a.wing p)
  have b : (run s 31).board (-5,2)=false := by
    refine (Spar.carry (k:=20) (by decide) j.atP ?_).trans r
    intro k l m e
    have x := Mast.equal (e.trans j.atP.symm)
    rcases (show k=23 ∨ k=27 by omega) with rfl|rfl
    · exact a.left23 e
    exact a.left27 r (Spar.prior (i:=29) y) e
  have v : Pin s 32 (-6,2) .west := j.next b
  exact absurd (z.face.symm.trans v.face) (by decide)

#print axioms Panel.left23
#print axioms Panel.left27
#print axioms Panel.hook
end LangtonsAnt.Pigment.Gaff
