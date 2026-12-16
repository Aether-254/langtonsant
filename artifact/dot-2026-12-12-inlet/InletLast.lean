import InletLayer

/-!
# The three forced positions behind an east-facing record

The entry at time n+3 forces the last three relative positions.
It fixes the last two headings. The third-last heading remains
a genuine branch: north leaves black, south leaves white.
-/
namespace LangtonsAnt.Pigment.Inlet
set_option maxHeartbeats 770000
variable {s : State} {i n : Nat}

theorem move_into (s : State) (i : Nat) :
    move (run s i).pos (run s (i+1)).dir=(run s (i+1)).pos := rfl

theorem turn_into (s : State) (i : Nat) :
    turn (readColor s i) (run s i).dir=(run s (i+1)).dir := rfl

theorem Arrival.back_one (e : Arrival s (n+3)) :
    (run s (n+2)).pos=(-1,0) ∧ (run s (n+2)).dir=.north := by
  have v := move_into s (n+2)
  rw [e.east,e.origin] at v
  have p : (run s (n+2)).pos=(-1,0) := by
    simp only [move,Prod.mk.injEq] at v
    apply Prod.ext <;> simp only <;> omega
  refine ⟨p,?_⟩
  have a := e.one_axis (i:=n+2) (by rw [p];rfl)
  have l := e.one (i:=n+1) (by omega)
  have u := move_into s (n+1)
  rw [p] at u
  cases d : (run s (n+2)).dir <;> rw [d] at a u
  · contradiction
  · simp only [move,Prod.mk.injEq] at u;unfold weight at l;omega
  contradiction

theorem Arrival.back_two (e : Arrival s (n+3)) :
    (run s (n+1)).pos=(-1,-1) ∧ (run s (n+1)).dir=.east := by
  have v := move_into s (n+1)
  rw [e.back_one.2,e.back_one.1] at v
  have p : (run s (n+1)).pos=(-1,-1) := by
    simp only [move,Prod.mk.injEq] at v
    apply Prod.ext <;> simp only <;> omega
  refine ⟨p,?_⟩
  have a := e.two_axis (i:=n+1) (by rw [p];rfl)
  have l := e.one (i:=n) (by omega)
  have u := move_into s n
  rw [p] at u
  cases d : (run s (n+1)).dir <;> rw [d] at a u
  · contradiction
  · contradiction
  simp only [move,Prod.mk.injEq] at u;unfold weight at l;omega

theorem Arrival.back_three (e : Arrival s (n+3)) :
    (run s n).pos=(-2,-1) ∧ ((run s n).dir=.north ∨ (run s n).dir=.south) := by
  have v := move_into s n
  rw [e.back_two.2,e.back_two.1] at v
  have d := turn_into s n
  rw [e.back_two.2] at d
  refine ⟨?_,?_⟩
  · simp only [move,Prod.mk.injEq] at v
    apply Prod.ext <;> simp only <;> omega
  cases h : (run s n).dir <;> cases b : readColor s n <;>
    rw [b,h] at d <;> first | contradiction | exact .inl rfl | exact .inr rfl

theorem Arrival.first_pair (e : Arrival s (n+3)) :
    readColor s (n+1)=true ∧ readColor s (n+2)=false := by
  have v := turn_into s (n+1)
  have w := turn_into s (n+2)
  rw [e.back_two.2,e.back_one.2] at v
  rw [e.back_one.2,e.east] at w
  constructor
  · cases h : readColor s (n+1) <;> rw [h] at v <;> first | rfl | contradiction
  cases h : readColor s (n+2) <;> rw [h] at w <;> first | rfl | contradiction

theorem Arrival.entry_credit (e : Arrival s (n+3)) :
    ∃ i<n+1, (run s i).pos=(-1,-1) := by
  have v := e.first_pair.1
  unfold readColor at v
  rw [e.back_two.1] at v
  exact (e.ink (by omega) (by decide)).mp v

#print axioms Arrival.back_one
#print axioms Arrival.back_two
#print axioms Arrival.back_three
#print axioms Arrival.first_pair
#print axioms Arrival.entry_credit
end LangtonsAnt.Pigment.Inlet
