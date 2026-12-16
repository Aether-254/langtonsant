import DavitDock

/-!
# The early ridge at local index 12

After the first height-zero contact at 12, the four following
positions are fixed. In particular the higher western neighbor
cannot have been consumed at 13, and was not reached at 9.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Ridge (s : State) : Prop where
  base : Pin s 12 (-2,2) .east
  low : Pin s 13 (-2,1) .south
  turn : Pin s 14 (-3,1) .west
  up : Pin s 15 (-3,2) .north
  tip : Pin s 16 (-4,2) .west

theorem ridge (a : Launch s) (h : weight (run s 12).pos=0) : Ridge s := by
  cases a.turn with
  | west _ _ c | side _ c =>
    have v := c 12 (by decide) (by decide)
    omega
  | deep b _ g =>
    have w := g 12 (by decide) (by omega)
    have y := west (i:=12) a.lamps.retreat.1 (by decide)
    simp only at y
    unfold weight at h
    have p : (run s 12).pos=(-2,2) := by apply Prod.ext <;> simp only <;> omega
    have r : Pin s 12 (-2,2) .east :=
      ⟨p,Mast.from_left (move_into s 11) (by
        rw [show 11+1=12 by rfl,p];have v := a.eleven;simp only;omega)⟩
    obtain ⟨j,k,l,_⟩ := Mast.ridge a.lamps b r a.pale
    exact ⟨r,j,k,l,b⟩

theorem Ridge.white (g : Ridge s) (a : Launch s)
    (w : s.board (-4,3)=false) (h : (run s 17).pos=(-4,3)) :
    (run s 17).board (-4,3)=false := by
  have x : (run s 8).board (-4,3)=false := by rw [a.lamps.retreat.2.1];exact w
  refine (Spar.carry (k:=8) (by decide) h ?_).trans x
  intro i l b m
  have d := Mast.equal (m.trans h.symm)
  rcases (show i=9 ∨ i=13 by omega) with rfl|rfl
  · have v := Tern.climb (run s 8) 1
    rw [←run_add,show 8+1=9 by rfl,a.lamps.retreat.1.atP,
      a.lamps.retreat.1.face,show tax .west=1 by rfl,m] at v
    have y : 0≤tax (run s 9).dir := by unfold tax;split <;> omega
    simp only at v;omega
  rw [g.low.atP] at m;exact absurd m (by decide)

#print axioms ridge
#print axioms Ridge.white
end LangtonsAnt.Pigment.Davit
