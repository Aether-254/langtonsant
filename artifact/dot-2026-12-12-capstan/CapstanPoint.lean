import CapstanSpan

/-!
# A one-sided charge and a square diameter

For the displacement alone stop at the first arrival at
the observed column. Only one phase unit is lost regardless
of the number of active columns.
-/
namespace LangtonsAnt.Foreland.Capstan
open Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

theorem Pair.target (u : Pair) (s : State) (N : Nat) :
    42*gain s N+16*(13-gain s N)≤N+321+320*(dirty s N).length := by
  by_cases h : s.pos.1<x s N
  · obtain ⟨j,_,l,e,w⟩ := first h (Int.le_refl (x s N))
    have a : Cover s j (dirty s N) := by
      intro k c g v
      exact dirty_iff.mpr ⟨⟨_,active_iff.mpr ⟨⟨k,by omega,rfl⟩,g⟩,rfl⟩,v,w k c⟩
    have p := u.long.cover a
    have q := u.short.cover a
    have r := joint s j
    have t : phase (run s j)≤1 := by unfold phase;split <;> omega
    rw [e] at p q r
    unfold gain;omega
  rw [show gain s N=0 by unfold gain;omega];omega

theorem Pair.endpoint (u : Pair) (s : State) (N : Nat) :
    42*box (run s N).pos s.pos ≤ N+321+320*(active s N).length := by
  have a (r : Direction) : 42*(axis r (run s N).pos-axis r s.pos).toNat ≤
      N+321+320*(active s N).length := by
    have v := u.target (rotateState r s) N
    have y := projection r s N
    rw [gain,x,rotate_run] at v
    unfold axis
    unfold columns at y
    change 42*((rotateState r (run s N)).pos.1-(rotateState r s).pos.1).toNat≤_
    omega
  have e := a .north
  have w := a .south
  have n := a .east
  have y := a .west
  simp only [axis,rotatePoint,box] at e w n y ⊢;omega

theorem Pair.diameter (u : Pair) (m : i≤N) (n : j≤N) :
    42*box (run s i).pos (run s j).pos ≤ N+615+320*(active s N).length := by
  have a (r : Direction) :
      42*(axis r (run s i).pos-axis r (run s j).pos).natAbs≤
      N+615+320*(active s N).length := by
    have z := (simple (rotateState r s) N).1.length_le_of_subset (transported _ _ _)
    rw [List.length_map] at z
    have t := cost (rotateState r s) N
    exact Nat.le_trans (u.rotated r m n) (Nat.add_le_add (Nat.le_refl _)
      (Nat.mul_le_mul_left _ (Nat.le_trans t z)))
  have e := a .north
  have y := a .east
  simp only [axis,rotatePoint,box] at e y ⊢;omega

#print axioms Pair.target
#print axioms Pair.endpoint
#print axioms Pair.diameter
end LangtonsAnt.Foreland.Capstan
