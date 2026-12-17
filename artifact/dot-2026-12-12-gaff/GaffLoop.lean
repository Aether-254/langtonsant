import GaffLaunch

/-!
# The western loop passes below both rows

The corner first turns south and then north. Because the
neighbor above still reads black, the next move is west.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Loop (s : State) : Prop where
  entry : Pin s 18 (-5,1) .west
  fuel : Pale s 18
  lower : Wake.Below s 20
  clear : (run s 18).board (-4,1)=false

theorem loop (a : Launch s) : Loop s := by
  have p := a.turn
  have h : Pin s 13 (-4,-1) .south := p.next a.b
  have i : Pin s 14 (-3,-1) .east := h.next (p.keep a.c (by decide))
  have j : Pin s 15 (-3,0) .north := i.next (h.keep (p.keep a.d (by decide)) (by decide))
  have k : Pin s 16 (-4,0) .west :=
    j.next (i.keep (h.keep (p.keep a.e (by decide)) (by decide)) (by decide))
  have l : Pin s 17 (-4,1) .north :=
    k.next (j.keep (i.keep (h.keep (p.toggle a.b) (by decide)) (by decide)) (by decide))
  have f := k.keep (j.keep (i.keep (h.keep (p.keep a.f (by decide)) (by decide))
    (by decide)) (by decide)) (by decide)
  have m : Pin s 18 (-5,1) .west := l.next f
  have t := (a.pale.keep p (by decide) (by decide)).keep h (by decide) (by decide)
  have u := (t.keep i (by decide) (by decide)).keep j (by decide) (by decide)
  have y := (u.keep k (by decide) (by decide)).keep l (by decide) (by decide)
  exact ⟨m,y,a.lower.walk k.atP (by decide),l.toggle f⟩

#print axioms loop
end LangtonsAnt.Pigment.Gaff
