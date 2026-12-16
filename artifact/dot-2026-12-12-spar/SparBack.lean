import SparAnchor

/-!
# Reading an east arrival backwards

If the horizontal coordinate three updates before the arrival
is strictly smaller, the previous horizontal heading must be east.
This determines a forbidden pair of white colors and the black
predecessor's exact upper approach.
-/
namespace LangtonsAnt.Pigment.Spar
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

variable {x y : Int}

theorem prior (a : Pin s (i+1) (x,y) .east) : (run s i).pos=(x-1,y) := by
  have h := move_into s i
  rw [a.face,a.atP] at h
  simp only [move,Prod.mk.injEq] at h
  apply Prod.ext <;> simp only <;> omega

theorem lower (a : Pin s (i+2) (x,y) .east)
    (w : (run s (i+1)).board (x-1,y)=false) :
    (run s i).pos=(x-1,y-1) ∧ (run s (i+1)).dir=.north := by
  have b := turn_into s (i+1)
  rw [a.face,readColor,prior a,w] at b
  have north : ∀ d, turn false d=.east → d=.north := by intro d;cases d <;> decide
  have d := north _ b
  have h := move_into s i
  rw [d,prior a] at h
  simp only [move,Prod.mk.injEq] at h
  exact ⟨by apply Prod.ext <;> simp only <;> omega,d⟩

theorem upper (a : Pin s (i+2) (x,y) .east)
    (w : (run s (i+1)).board (x-1,y)=true) :
    (run s i).pos=(x-1,y+1) ∧ (run s (i+1)).dir=.south := by
  have b := turn_into s (i+1)
  rw [a.face,readColor,prior a,w] at b
  have south : ∀ d, turn true d=.east → d=.south := by intro d;cases d <;> decide
  have d := south _ b
  have h := move_into s i
  rw [d,prior a] at h
  simp only [move,Prod.mk.injEq] at h
  exact ⟨by apply Prod.ext <;> simp only <;> omega,d⟩

theorem noWhite (a : Pin s (i+3) (x,y) .east) (l : (run s i).pos.1<x)
    (w : (run s (i+2)).board (x-1,y)=false)
    (m : (run s (i+1)).board (x-1,y-1)=false) : False := by
  obtain ⟨b,d⟩ := lower a w
  have c := turn_into s (i+1)
  rw [d,readColor,b,m] at c
  have west : ∀ d, turn false d=.north → d=.west := by intro d;cases d <;> decide
  have h := move_into s i
  rw [west _ c,b] at h
  simp only [move,Prod.mk.injEq] at h
  omega

theorem highPin (a : Pin s (i+3) (x,y) .east) (l : (run s i).pos.1<x)
    (w : (run s (i+2)).board (x-1,y)=true) : Pin s (i+1) (x-1,y+1) .east := by
  obtain ⟨b,d⟩ := upper a w
  refine ⟨b,?_⟩
  have c := turn_into s (i+1)
  rw [d] at c
  have pair : ∀ d u, turn u d=.south → d=.east ∨ d=.west := by
    intro d u;cases d <;> cases u <;> decide
  rcases pair _ _ c with h|h
  · exact h
  have z := move_into s i
  rw [h,b] at z
  simp only [move,Prod.mk.injEq] at z
  omega

#print axioms prior
#print axioms lower
#print axioms upper
#print axioms noWhite
#print axioms highPin
end LangtonsAnt.Pigment.Spar
