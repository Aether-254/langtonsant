import WakeColors

/-!
# First and second east arrivals to the same pivot are separated

The first pivot entry comes through a north-facing white read of
Q₂. A four-step loop back to this pivot would require a second
north-facing white read of Q₂ with no intervening visit, impossible.
-/
namespace LangtonsAnt.Pigment.Wake
open Inlet Sluice
set_option maxHeartbeats 830000
variable {s : State} {m n i j : Nat}

theorem start_hit (e : Fresh s n) (x : (run s i).pos=A 1) (u : i<n+1) :
    ∃ j, i=j+1 ∧ (run s j).pos=Q 2 ∧ readColor s j=false := by
  cases i with
  | zero =>
    have b := e.low
    rw [run_zero] at x
    rw [x,Sluice.layer 1] at b;omega
  | succ j =>
    obtain ⟨p,d⟩ := (after (i:=2) e.toArrival (j:=j) (by omega)).mp x
    refine ⟨j,rfl,p,?_⟩
    rcases low_axis e.toArrival p with h|h
    · have y := turn_into s j
      rw [h,d] at y
      cases a : readColor s j <;> rw [a] at y <;> first | rfl | contradiction
    cases j with
    | zero =>
      have b := e.low
      rw [run_zero] at p
      rw [p,lower] at b;omega
    | succ m =>
      have y := (before (i:=2) e.toArrival (k:=m) (by omega)).mpr ⟨p,h⟩
      exact False.elim (e.early (by omega) y x)

theorem four_back (e : Fresh s (j+4)) (x : (run s (j+1)).pos=A 1)
    (z : (run s j).pos=Q 2) (b : readColor s j=false) : False := by
  obtain ⟨y,d⟩ := (before e.toArrival (by omega)).mp x
  have h := move_into s (j+2)
  rw [y] at h
  have face := turn_into s (j+2)
  rw [d] at face
  have u : (run s (j+3)).pos.2= -2 := by
    rw [←h,←face]
    cases readColor s (j+2) <;> rfl
  have g := move_into s (j+3)
  rw [e.back_three.1] at g
  have w : (run s (j+4)).dir=.north := by
    cases a : (run s (j+4)).dir <;> rw [a] at g <;>
      first | rfl | (simp only [move,Prod.mk.injEq] at g;omega)
  have a : (run s (j+4)).board (Q 2)=true := by
    have c : Q 2≠(run s (j+3)).pos := by
      intro v
      rw [←v] at u
      contradiction
    rw [other c,other (by rw [y];decide),other (by rw [x];decide),self_read z,b]
    rfl
  have l := turn_into s (j+4)
  rw [e.back_two.2,w,readColor,e.back_three.1] at l
  change (run s (j+4)).board (-2,-1)=true at a
  rw [a] at l
  contradiction

theorem chess (s : State) (n : Nat) :
    weight (run s n).pos%2=(weight s.pos+n)%2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←move_into s n]
    cases (run s (n+1)).dir <;> simp only [weight,move] at * <;> omega

theorem earlier (e : Fresh s n) (x : (run s i).pos=A 1) (h : i<n+1) : i+5≤n := by
  have a := chess s i
  have b := chess s n
  rw [x,Sluice.layer 1] at a
  rw [e.back_three.1,show weight (-2,-1)= -3 by rfl] at b
  rcases (show i+1=n ∨ i+3=n ∨ i+5≤n by omega) with u|u|u
  · obtain ⟨y,_⟩ := (before e.toArrival (by omega)).mp x
    rw [u,e.back_three.1] at y
    contradiction
  · obtain ⟨j,rfl,z,v⟩ := start_hit e x h
    have l : n=j+4 := by omega
    subst l
    exact False.elim (four_back e x z v)
  exact u

#print axioms start_hit
#print axioms four_back
#print axioms chess
#print axioms earlier
end LangtonsAnt.Pigment.Wake
