import YokeOrigin

/-!
# A common 32-update minimum after every gap through 24

The first theorem uses only a high record with profile
(q₂,q₃,q₄)=(3,0,0); the second obtains the receipt from
the preceding gap. A following record is a hypothesis.
-/
namespace LangtonsAnt.Pigment.Yoke
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem bound (w : Span f r u v p q) (b : Jib.Bare f.toState u r p) : u+32≤v := by
  have h := Jib.thirty w b
  have a := Mast.parity w
  apply Nat.le_of_not_gt
  intro c
  exact impossible (Jib.chart w.first b) (drops w.first b)
    (Spar.anchor (j:=28) w (by omega)).1

theorem next (z : Span f r t u o p) (l : u≤t+24) (w : Span f r u v p q) : u+32≤v :=
  bound w (Jib.bare z l)

theorem pair (z : Span f r t u o p) (l : u<t+26)
    (m : u≠t+10) (h : u≠t+18) (w : Span f r u v p q) :
    t+52≤v ∧ u+32≤v := by
  have y := Mast.parity z
  have b := next z (by omega) w
  refine ⟨?_,b⟩
  rcases Wake.roster z with ⟨_,a,_⟩|⟨_,_,a,_⟩|⟨_,_,a,_⟩|⟨_,a⟩ <;> omega

#print axioms bound
#print axioms next
#print axioms pair
end LangtonsAnt.Pigment.Yoke
