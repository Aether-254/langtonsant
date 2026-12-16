import BrailFlip

/-!
# The index-12 ridge cannot close at the origin

The return deadline forces descent then east. At step 18
that reverses the horizontal approach from 14, so the new
read would send the ant north a second time.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem early (a : Bow s 0) (g : Ridge s) : False := by
  have b : (run s 16).board (-4,2)=true := by
    cases h : (run s 16).board (-4,2) with
    | true => rfl
    | false =>
      have p : Pin s 17 (-4,3) .north := g.tip.next h
      have v := a.fall (i:=17) (by decide)
      rw [p.atP] at v
      exact False.elim (absurd v (by decide))
  have p : Pin s 17 (-4,1) .south := g.tip.next b
  cases h : (run s 17).board (-4,1) with
  | true =>
    have q : Pin s 18 (-3,1) .east := p.next h
    exact a.clash g.turn g.up.face q (.inl ⟨rfl,rfl⟩)
  | false =>
    have q : Pin s 18 (-5,1) .west := p.next h
    have v := west (i:=22) q (by decide)
    rw [a.low] at v;exact absurd v (by decide)

#print axioms early
end LangtonsAnt.Pigment.Brail
