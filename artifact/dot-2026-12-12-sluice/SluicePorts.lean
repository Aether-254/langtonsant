import InletCofinal

/-!
# Two rows below an east record

A i is on the twice-behind layer. Q i is immediately below it.
The two upper neighbors of Q i are A i and A (i−1).
-/
namespace LangtonsAnt.Pigment.Sluice
open Inlet
set_option maxHeartbeats 830000
variable {s : State} {n k j : Nat} {p q : Point} {i : Int}

def A (i : Int) : Point := (-i,i-2)
def Q (i : Int) : Point := (-i,i-3)

theorem layer (i : Int) : weight (A i)= -2 := by unfold weight A;simp;omega
theorem lower (i : Int) : weight (Q i)= -3 := by unfold weight Q;simp;omega
theorem center (i : Int) : Q i=(-2,-1) ↔ i=2 := by
  simp only [Q,Prod.mk.injEq];omega

theorem high_axis (e : Arrival s (n+3)) (x : (run s j).pos=A i) (h : j≤n+1) :
    (run s j).dir=.east := by
  cases j with
  | zero =>
    have u := e.start
    rw [run_zero] at x
    rw [x,layer] at u;omega
  | succ j =>
    have y := e.two_axis (i:=j+1) (by rw [x,layer])
    have l := e.one (i:=j) (by omega)
    have z := move_into s j
    rw [x] at z
    cases d : (run s (j+1)).dir <;> rw [d] at y z <;>
      first | rfl | contradiction |
        (simp only [move,A,Prod.mk.injEq] at z;unfold weight at l;omega)

theorem low_axis (e : Arrival s (n+3)) (x : (run s j).pos=Q i) :
    (run s j).dir=.north ∨ (run s j).dir=.south := by
  have u := e.parity j
  rw [axisParity,x,lower] at u
  cases h : (run s j).dir <;> rw [h] at u <;> first | contradiction | exact .inl rfl | exact .inr rfl

theorem before (e : Arrival s (n+3)) (h : k+1≤n) :
    (run s k).pos=A i ↔ (run s (k+1)).pos=Q i ∧ (run s (k+1)).dir=.south := by
  constructor
  · intro x
    have b := e.two (i:=k) (by omega) (by rw [x,layer])
    have d := turn_into s k
    rw [b,high_axis e x (by omega)] at d
    have u : (run s (k+1)).dir=.south := d.symm
    refine ⟨?_,u⟩
    rw [←move_into s k,x,u]
    apply Prod.ext <;> simp only [move,Q,A] <;> omega
  rintro ⟨x,d⟩
  have u := move_into s k
  rw [x,d] at u
  simp only [move,Q,Prod.mk.injEq] at u
  apply Prod.ext <;> simp only [A] <;> omega

theorem after (e : Arrival s (n+3)) (h : j≤n) :
    (run s (j+1)).pos=A (i-1) ↔ (run s j).pos=Q i ∧ (run s (j+1)).dir=.east := by
  constructor
  · intro x
    have d := high_axis e x (by omega)
    have u := move_into s j
    rw [x,d] at u
    refine ⟨?_,d⟩
    simp only [move,A,Prod.mk.injEq] at u
    apply Prod.ext <;> simp only [Q] <;> omega
  rintro ⟨x,d⟩
  rw [←move_into s j,x,d]
  apply Prod.ext <;> simp only [move,Q,A] <;> omega

#print axioms layer
#print axioms lower
#print axioms center
#print axioms high_axis
#print axioms low_axis
#print axioms before
#print axioms after
end LangtonsAnt.Pigment.Sluice
