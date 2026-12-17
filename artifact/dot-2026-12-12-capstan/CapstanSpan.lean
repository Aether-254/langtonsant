import CapstanTariff

/-!
# Arbitrary temporal order of the two observations

Use the two actual extrema including both endpoints. They
need not be ordered in time, and neither needs to be the
position at the end of the window.
-/
namespace LangtonsAnt.Foreland.Capstan
open Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def Ends (s : State) (i j N : Nat) :=
  i≤N ∧ j≤N ∧ ∀ t≤N, x s j≤x s t ∧ x s t≤x s i

theorem ends (s : State) (N : Nat) : ∃ i j, Ends s i j N := by
  obtain ⟨i,h,v⟩ := maximum Prod.fst s N
  obtain ⟨j,k,w⟩ := maximum (fun p => -p.1) s N
  refine ⟨i,j,h,k,fun t l => ⟨?_,v t l⟩⟩
  have z : -x s t≤ -x s j := w t l
  omega

theorem Ends.regions (h : Ends s i j N) (m : k≤N) :
    s.pos.1-(gain (back s) j : Int)≤x s k ∧ x s k≤s.pos.1+gain s i := by
  have y := h.2.2 k m
  unfold gain
  rw [reversed,show (back s).pos.1= -s.pos.1 by rfl];omega

theorem Ends.last (h : Ends s i j N) :
    (x s N-s.pos.1).natAbs≤max (gain s i) (gain (back s) j) := by
  have y := h.regions (Nat.le_refl _)
  omega

theorem Pair.span (u : Pair) (m : i≤N) (n : j≤N) :
    42*(x s i-x s j).natAbs≤N+615+320*price s N := by
  obtain ⟨e,w,h⟩ := ends s N
  have t := u.rebate h.1 h.2.1 h.last
  have z := h.regions m
  have y := h.regions n
  dsimp only at t
  omega

theorem Pair.rotated (u : Pair) (r : Direction) (m : i≤N) (n : j≤N) :
    42*(axis r (run s i).pos-axis r (run s j).pos).natAbs ≤
      N+615+320*price (rotateState r s) N := by
  have h := u.span (s:=rotateState r s) m n
  rw [x,x,rotate_run,rotate_run] at h
  exact h

#print axioms ends
#print axioms Ends.regions
#print axioms Ends.last
#print axioms Pair.span
#print axioms Pair.rotated
end LangtonsAnt.Foreland.Capstan
