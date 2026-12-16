import SparMiddle
import MastWindow

/-!
# Saturating the approach to a step-22 pivot

The step-21 color is carried, not an initial whiteness
assumption. One horizontal bound and one vertical bound then
exclude all diagonal contacts from k through 21.
-/
namespace LangtonsAnt.Pigment.Jib
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

variable {a : Int}

structure Shelf (s : State) (a : Int) : Prop where
  target : (run s 22).pos=(a,-a)
  early : ∀ i, i<22 → weight (run s i).pos=0 →
    (run s i).pos.1=0 ∨ (run s i).pos.1=a

theorem clear (x : Pin s k q .west) (g : 2*q.1+22≤2*a+k) (b : k≤21)
    (p : Pin s 22 (a,-a) .east) (w : (run s k).board (a-1,-a)=false)
    (l : k≤i) (u : i<22) : weight (run s i).pos<0 := by
  have bound (j : Nat) (y : k≤j) :
      2*(run s j).pos.1-tax (run s j).dir≤2*a+j-23 := by
    have h := Wake.travel (run s k) (j-k)
    rw [←run_add,show k+(j-k)=j by omega,x.atP,x.face,show tax .west=1 by rfl] at h
    omega
  have prev := Spar.prior (i:=21) p
  have c : (run s 21).board (a-1,-a)=false := by
    refine (Spar.carry b prev ?_).trans w
    intro j y t h
    have m := bound j y
    have n : tax (run s j).dir≤1 := by unfold tax;split <;> omega
    rw [h] at m
    simp only at m
    omega
  by_cases h : i=21
  · rw [h,prev];unfold weight;omega
  have z := (Spar.lower (i:=20) p c).1
  have v := Mast.fall (run s i) (20-i)
  rw [←run_add,show i+(20-i)=20 by omega,z] at v
  simp only at v
  have lo : 0≤tax (run s 20).dir := by unfold tax;split <;> omega
  have hi : tax (run s i).dir≤1 := by unfold tax;split <;> omega
  have m := bound i l
  unfold weight
  omega

#print axioms clear
end LangtonsAnt.Pigment.Jib
