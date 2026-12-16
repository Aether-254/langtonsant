import BrailClock

/-!
# Available pivot coordinates and horizontal displacement

A closing pivot is a repeated earlier contact. In the last
credit case, eight updates from the western corner allow at
most four vertical moves. Hence only three even coordinates
can occur.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem range (a : Dock s x) : x=0 ∨ x= -2 ∨ x= -4 := by
  rcases credit a with b|⟨b,_⟩|h
  · exact .inl b
  · exact .inr (.inl b)
  have p := a.lamps.retreat.1
  have c := a.anchor.residue
  rw [a.atP] at c
  have v := west (i:=16) p (by decide)
  have w := Tern.climb (run s 8) 8
  rw [←run_add,show 8+8=16 by rfl,p.atP,p.face,show tax .west=1 by rfl,h] at w
  have u : 0≤tax (run s 16).dir := by unfold tax;split <;> omega
  rw [h] at v
  simp only at c v w;omega

theorem near (a : Launch s) : (run s 18).pos.1≤ -1 := by
  cases a.turn with
  | west h m _ =>
    have v := west (i:=18) h (by decide)
    omega
  | side h _ =>
    have v := west (i:=18) h (by decide)
    simp only at v;omega
  | deep h _ _ =>
    have v := west (i:=18) h (by decide)
    simp only at v;omega

theorem Bow.right (a : Bow s x) (h : i≤22) :
    2*(run s i).pos.1+i≤2*x+21 := by
  have b := drift (run s i) (22-i)
  rw [←run_add,show i+(22-i)=22 by omega,a.low] at b
  have c : tax (run s 22).dir≤1 := by unfold tax;split <;> omega
  have d : 0≤tax (run s i).dir := by unfold tax;split <;> omega
  simp only at b;omega

#print axioms range
#print axioms near
#print axioms Bow.right
end LangtonsAnt.Pigment.Brail
