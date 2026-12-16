import FinReach

/-!
# Exact counts of observed first-record gaps

An occurrence is counted by its ending time j. The start must
be at or after t. Counts include the terminal gap and exclude no
eligible occurrence from the inspected time interval.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

def Ends (f : FiniteState) (r : Direction) (t k j : Nat) :=
  ∃ i x y, t≤i ∧ Span f r i j x y ∧ j=i+k

noncomputable def count (f : FiniteState) (r : Direction) (t k : Nat) : Nat → Nat
  | 0 => 0
  | v+1 => count f r t k v + (if Ends f r t k (v+1) then 1 else 0)

theorem Ends.after (a : Ends f r t k v) : t+8≤v := by
  obtain ⟨_,_,_,l,z,_⟩ := a
  have h := z.eight;omega

theorem positive : 0<count f r t k v ↔ ∃ j, j≤v ∧ Ends f r t k j := by
  induction v with
  | zero =>
    rw [count]
    exact iff_of_false (by omega) (by rintro ⟨j,b,h⟩;have u := h.after;omega)
  | succ v ih =>
    rw [count]
    by_cases a : Ends f r t k (v+1)
    · rw [ite_eq_left a]
      exact iff_of_true (by omega) ⟨_,Nat.le_refl _,a⟩
    rw [ite_eq_right a,Nat.add_zero,ih]
    constructor
    · rintro ⟨j,l,h⟩;exact ⟨j,by omega,h⟩
    rintro ⟨j,l,h⟩
    have b : j≠v+1 := fun e => a (e ▸ h)
    exact ⟨j,by omega,h⟩

theorem mono (l : u≤v) : count f r t k u≤count f r t k v := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [count];omega

theorem still (b : u≤v) (h : ∀ j, u<j → j≤v → ¬Ends f r t k j) :
    count f r t k v=count f r t k u := by
  induction b with
  | refl => rfl
  | @step v l ih =>
    rw [count,ite_eq_right (h (v+1) (Nat.lt_succ_of_le l) (Nat.le_refl _)),Nat.add_zero]
    exact ih (fun j x y => h j x (by omega))

#print axioms Ends.after
#print axioms positive
#print axioms mono
#print axioms still
end LangtonsAnt.Pigment.Cleat
