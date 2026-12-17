import GaffMoor

/-!
# The protected horizontal edge of the old bend

Through indices 20 to 36 the second coordinate never
exceeds two. This is a consequence of the forced return,
not a hypothesis about the region above the ant.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem Moor.low36 (z : Moor s) (a : Panel s) (l : 20≤i) (m : i≤36) :
    (run s i).pos.2≤2 := by
  by_cases h : i≤28
  · by_cases u : i<23
    · have b := Tern.climb (run s 20) (i-20)
      rw [←run_add,show 20+(i-20)=i by omega,a.frame.p.atP,a.frame.p.face,
        show tax .west=1 by rfl] at b
      have d := Boom.bit (run s i).dir
      simp only at b;omega
    have y := a.height (i:=i) (by omega);omega
  rcases (show i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [z.sink.atP];decide
  · rw [z.low.atP];decide
  · rw [z.back.atP];decide
  · rw [z.far.atP];decide
  · have y := move_into s 33
    rw [show 33+1=34 by rfl,z.lower] at y
    cases v : (run s 34).dir <;> rw [v] at y <;> simp only [move,Prod.mk.injEq] at y <;> omega
  · rw [z.lower];decide
  · rw [z.out.atP];decide
  rw [z.b.atP];decide

theorem Moor.east41 (z : Moor s) : (run s 41).pos.1= -2 := by
  rw [←show 40+1=41 by rfl,←move_into,←turn_into,z.endAt.atP,z.endAt.face]
  cases readColor s 40 <;> rfl

#print axioms Moor.low36
#print axioms Moor.east41
end LangtonsAnt.Pigment.Gaff
