import BoomClear

/-!
# The white western corner returns to a black site

That corner was read white at index 20. The only possible
intervening contact is at 24, when the ant is two columns
east instead. The returned west heading therefore turns south.
-/
namespace LangtonsAnt.Pigment.Reeve
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Chord (s : State) : Prop where
  west : Pin s 28 (-4,0) .west
  drop : Pin s 29 (-4,-1) .south
  clear : (run s 28).board (-2,0)=false

theorem far (a : Tern.Frame s) (x : (run s 20).board (-4,0)=false) :
    (run s 24).pos=(-2,0) := by
  have p := a.p
  have v : Pin s 21 (-4,1) .north := p.next x
  have w : Pin s 22 (-3,1) .east := v.next (p.keep a.up (by decide))
  have h := v.keep (p.keep a.a (by decide)) (by decide)
  have j : Pin s 23 (-3,0) .south := w.next h
  have b := w.keep (v.keep (p.keep a.b (by decide)) (by decide)) (by decide)
  have k : Pin s 24 (-2,0) .east := j.next b
  exact k.atP

theorem chord (a : Tern.Frame s) :
    (run s 28).board (-2,1)=true ∨ Chord s := by
  cases w : (run s 20).board (-4,0) with
  | true => exact .inl (((Spar.black a w).protect (by decide)).trans a.d)
  | false =>
    rcases (Spar.white a w).side with h|⟨_,c,p⟩
    · exact .inl h
    have b : (run s 28).board (-4,0)=true := by
      refine (Spar.carry (k:=21) (by decide) p.atP ?_).trans (a.p.toggle w)
      intro i l m k
      have d := Mast.equal (k.trans p.atP.symm)
      rw [show i=24 by omega,far a w] at k
      exact absurd k (by decide)
    exact .inr ⟨p,p.next b,c⟩

#print axioms far
#print axioms chord
end LangtonsAnt.Pigment.Reeve
