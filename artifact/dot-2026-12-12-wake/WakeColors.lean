import WakeReverse

/-!
# The two additional forced colors

At index t itself (before its read), (−3,0) is black and
(−3,−1) is white. In particular q₃ cannot be even in this branch.
-/
namespace LangtonsAnt.Pigment.Wake
open Inlet Sluice Palette Tack
set_option maxHeartbeats 825000
variable {s : State} {m n : Nat}

theorem Last.colors (a : Last s m) :
    readColor s (m+1)=true ∧ readColor s (m+2)=false := by
  have x := turn_into s (m+1)
  have y := turn_into s (m+2)
  rw [a.face,a.north] at x
  rw [a.north,a.high] at y
  constructor
  · cases u : readColor s (m+1) <;> rw [u] at x <;> first | rfl | contradiction
  cases u : readColor s (m+2) <;> rw [u] at y <;> first | rfl | contradiction

theorem after_read (e : Fresh s (m+4)) (h : Last s m) :
    (run s (m+4+3)).board (-3,-1)=false ∧
    (run s (m+4+3)).board (-3,0)=true := by
  constructor
  · rw [other (by rw [e.back_one.1];decide),other (by rw [e.back_two.1];decide),
      other (by rw [e.back_three.1];decide),other (by rw [h.top];decide),
      other (by rw [h.low];decide),self_read h.base,h.colors.1]
    rfl
  rw [other (by rw [e.back_one.1];decide),other (by rw [e.back_two.1];decide),
    other (by rw [e.back_three.1];decide),other (by rw [h.top];decide),
    self_read h.low,h.colors.2]
  rfl

structure Lamps (s : State) : Prop extends Four s where
  c4 : s.board (-2,0)=true
  c5 : s.board (-2,-1)=false
  c6 : s.board (-3,-1)=false
  c7 : s.board (-3,0)=true

theorem lamps (e : Fresh s n) (v : histogram s n 2=2) : Lamps (run s (n+3)) := by
  obtain ⟨m,g⟩ := Nat.le.dest (room e v)
  rw [Nat.add_comm] at g
  subst n
  have y := after_read e (last e v)
  refine ⟨Tack.front e.toArrival,?_,?_,y.1,y.2⟩
  · apply e.neighbor.mpr
    obtain ⟨j,b,h⟩ := e.two.mp v
    exact ⟨j,by omega,h⟩
  apply Bool.eq_false_iff.mpr
  intro b
  exact (central_bit e).mp b v

theorem third (e : Fresh s n) (v : histogram s n 2=2) :
    histogram s n 3=1+2*upperHits s n 3 ∧
    (histogram s n 3=1 ∨ histogram s n 3=3) := by
  have x := e.off (by decide : (3:Int)≠2)
  have y : bit s (Q 3) (n+3)=1 := Skiff.black.mpr (lamps e v).c7
  have a := e.upper 2
  have b := e.upper 3
  have c := e.three
  rw [y,show (3-1:Int)=2 by rfl] at x
  unfold histogram at v ⊢
  unfold upperHits
  omega

#print axioms Last.colors
#print axioms after_read
#print axioms lamps
#print axioms third
end LangtonsAnt.Pigment.Wake
