import BoomClear

/-!
# The (−3,1) bit after the black bend

The earlier leg lies below at 22. A visit at 26 would turn
through the freshly whitened (−4,0) in the wrong direction.
Consequently the observation at step 30 still reads white.
-/
namespace LangtonsAnt.Pigment.Boom
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem avoid (a : Tern.Frame s) (x : (run s 20).board (-4,0)=true)
    (e : tax (run s 26).dir=1) : (run s 26).pos≠(-3,1) := by
  intro w
  have b := (Spar.black a x 25 (by decide) (by decide)).1
  have d : (run s 25).pos≠(-2,1) := by
    intro z;rw [z] at b;exact absurd b (by decide)
  have p := horizontal (i:=25) w e d
  have h : Pin s 21 (-4,-1) .south := a.p.next x
  have n : (run s 24).pos≠(-4,2) := by
    have k := Tern.climb (run s 21) 3
    rw [←run_add,show 21+3=24 by rfl,h.atP,h.face,show tax .south=0 by rfl] at k
    have u : 0≤tax (run s 24).dir := by unfold tax;split <;> omega
    intro y;rw [y] at k;simp only at k;omega
  obtain ⟨r,g⟩ := under (i:=23) p (rise (i:=24) p n).1 (duck a x)
  have c : (run s 24).board (-4,0)=false :=
    (Spar.carry (k:=21) (by decide) r.atP (by intro i j l;omega)).trans (a.p.toggle x)
  exact Bool.noConfusion (c.symm.trans g)

theorem plain (a : Tern.Frame s) (e : tax (run s 26).dir=1)
    (z : (run s 30).pos=(-3,1)) : (run s 30).board (-3,1)=false := by
  cases x : (run s 20).board (-4,0) with
  | false => exact white a x z
  | true =>
    have h : Pin s 21 (-4,-1) .south := a.p.next x
    refine (Spar.carry (k:=20) (by decide) z ?_).trans a.a
    intro i l m y
    have t := Mast.equal (y.trans z.symm)
    rcases (show i=22 ∨ i=26 by omega) with rfl|rfl
    · have k := Tern.climb (run s 21) 1
      rw [←run_add,show 21+1=22 by rfl,h.atP,h.face,show tax .south=0 by rfl,y] at k
      have u : 0≤tax (run s 22).dir := by unfold tax;split <;> omega
      simp only at k;omega
    exact avoid a x e y

#print axioms avoid
#print axioms plain
end LangtonsAnt.Pigment.Boom
