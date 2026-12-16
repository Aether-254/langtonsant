import SparBack

/-!
# Local reverse implications at two consecutive turns

The lemmas use only positions or exact observed bits. The
predecessor of the first position is never presumed to be white.
-/
namespace LangtonsAnt.Pigment.Boom
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem horizontal (a : (run s (i+1)).pos=(x,y)) (b : tax (run s (i+1)).dir=1)
    (c : (run s i).pos≠(x+1,y)) : Pin s (i+1) (x,y) .east := by
  refine ⟨a,?_⟩
  have h := move_into s i
  rw [a] at h
  cases d : (run s (i+1)).dir with
  | east => rfl
  | north => rw [d] at b;exact absurd b (by decide)
  | south => rw [d] at b;exact absurd b (by decide)
  | west =>
    rw [d] at h
    simp only [move,Prod.mk.injEq] at h
    exact False.elim (c (by apply Prod.ext <;> simp only <;> omega))

theorem rise (a : Pin s (i+2) (x,y) .east)
    (b : (run s i).pos≠(x-1,y+1)) :
    (run s (i+1)).board (x-1,y)=false ∧ (run s (i+1)).dir=.north := by
  have w : (run s (i+1)).board (x-1,y)=false :=
    Bool.eq_false_iff.mpr fun u => b (Spar.upper a u).1
  exact ⟨w,(Spar.lower a w).2⟩

theorem under (a : Pin s (i+3) (x,y) .east)
    (w : (run s (i+2)).board (x-1,y)=false)
    (b : (run s i).pos≠(x,y-1)) :
    Pin s (i+1) (x-1,y-1) .east ∧ (run s (i+1)).board (x-1,y-1)=true := by
  obtain ⟨m,n⟩ := Spar.lower a w
  have c := turn_into s (i+1)
  rw [n,readColor,m] at c
  have pair : ∀ d u, turn u d=.north →
      (d=.east ∧ u=true) ∨ d=.west := by intro d u;cases d <;> cases u <;> decide
  rcases pair _ _ c with ⟨d,u⟩|d
  · exact ⟨⟨m,d⟩,u⟩
  have h := move_into s i
  rw [d,m] at h
  simp only [move,Prod.mk.injEq] at h
  exact False.elim (b (by apply Prod.ext <;> simp only <;> omega))

#print axioms horizontal
#print axioms rise
#print axioms under
end LangtonsAnt.Pigment.Boom
