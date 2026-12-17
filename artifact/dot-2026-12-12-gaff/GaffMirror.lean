import GaffPrior34
import BoomOuter

/-!
# Two south arrivals cannot repeat one eastward exit

For the second descent to be viable it would have to read
the same color after an intervening flip. The mod-four clock
ensures no third visit intervenes.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem mirror (x : Pin s 33 (-4,1) .south) (y : Pin s 37 (-4,1) .south)
    (l : (run s 34).pos=(-3,1)) (m : (run s 38).pos=(-3,1)) : False := by
  cases b : (run s 33).board (-4,1) with
  | false =>
    have k : Pin s 34 (-5,1) .west := x.next b
    exact absurd (l.symm.trans k.atP) (by decide)
  | true =>
    have c : (run s 37).board (-4,1)=false :=
      (Spar.carry (k:=34) (by decide) y.atP (by intro i h n;omega)).trans (x.toggle b)
    have k : Pin s 38 (-5,1) .west := y.next c
    exact absurd (m.symm.trans k.atP) (by decide)

theorem Panel.north35 (a : Panel s) (c : Quiet s) (p : (run s 35).pos=(-3,2)) :
    Pin s 35 (-3,2) .north ∧ (run s 34).pos=(-3,1) := by
  have g := move_into s 34
  rw [show 34+1=35 by rfl,p] at g
  have h := Boom.cycle a.reach.chart 35
  rw [p] at h
  cases d : (run s 35).dir with
  | east => rw [d] at h;exact False.elim (absurd h (by decide))
  | west => rw [d] at h;exact False.elim (absurd h (by decide))
  | north =>
    rw [d] at g;simp only [move,Prod.mk.injEq] at g
    exact ⟨⟨p,d⟩,by apply Prod.ext <;> simp only <;> omega⟩
  | south =>
    rw [d] at g;simp only [move,Prod.mk.injEq] at g
    exact False.elim (a.over34 c (by apply Prod.ext <;> simp only <;> omega))

theorem Panel.shadow35 (a : Panel s) (p : (run s 35).pos=(-3,2)) :
    (run s 35).board (-3,2)=true :=
  (Boom.keep p a.reach.up31).trans
    ((a.reach.guard.pass.protect (by decide)).trans a.reach.chart.c)

#print axioms mirror
#print axioms Panel.north35
#print axioms Panel.shadow35
end LangtonsAnt.Pigment.Gaff
