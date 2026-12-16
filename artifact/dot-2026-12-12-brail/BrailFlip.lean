import BrailBow

/-!
# Opposite entries preserve the upward departure after a flip

The visits are exactly four updates apart, so there is no
intervening read at the shared point. With the closing pivot
at the origin the repeated ascent is too high to return in time.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem opposed {e : Direction} (h : d=.west ∧ e=.east ∨ d=.east ∧ e=.west)
    (b : Bool) (g : turn b d=.north) : turn (!b) e=.north := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases b <;> first | rfl | contradiction

theorem repeatNorth {e : Direction} (p : Pin s 14 (-3,1) d)
    (w : (run s 15).dir=.north) (q : Pin s 18 (-3,1) e)
    (h : d=.west ∧ e=.east ∨ d=.east ∧ e=.west) : (run s 19).pos=(-3,2) := by
  have v := turn_into s 14
  rw [readColor,p.atP,p.face,show 14+1=15 by rfl,w] at v
  have k : (run s 18).board (-3,1)=(!(run s 14).board (-3,1)) := by
    refine (Spar.carry (k:=15) (by decide) q.atP ?_).trans (p.toggle rfl)
    intro i b c;omega
  have m := turn_into s 18
  rw [readColor,q.atP,q.face,k,opposed h _ v,show 18+1=19 by rfl] at m
  rw [←show 18+1=19 by rfl,←move_into s 18,q.atP,show 18+1=19 by rfl,←m];rfl

theorem Bow.fall (a : Bow s 0) (l : i≤22) : 2*(run s i).pos.2+i≤21 := by
  have v := Mast.fall (run s i) (22-i)
  rw [←run_add,show i+(22-i)=22 by omega,a.low] at v
  have u : 0≤tax (run s 22).dir := by unfold tax;split <;> omega
  have w : tax (run s i).dir≤1 := by unfold tax;split <;> omega
  simp only at v;omega

theorem Bow.clash {e : Direction} (a : Bow s 0) (p : Pin s 14 (-3,1) d)
    (w : (run s 15).dir=.north) (q : Pin s 18 (-3,1) e)
    (h : d=.west ∧ e=.east ∨ d=.east ∧ e=.west) : False := by
  have v := a.fall (i:=19) (by decide)
  rw [repeatNorth p w q h] at v
  exact absurd v (by decide)

#print axioms opposed
#print axioms repeatNorth
#print axioms Bow.fall
#print axioms Bow.clash
end LangtonsAnt.Pigment.Brail
