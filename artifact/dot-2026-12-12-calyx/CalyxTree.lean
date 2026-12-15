import CalyxSquare
import CalyxEye

/-!
# Submultiplicative language and a strict exponential upper bound

The observer overcounts: no converse from local checks to
compatibility with one actual board is asserted.
-/
namespace LangtonsAnt.Pigment.Calyx
open Ledger
set_option maxHeartbeats 1000000
variable {n k : Nat} {xs : List Bool}

def joins (xs ys : List (List Bool)) := xs.flatMap fun a => ys.map (a++·)

theorem join_size (xs ys : List (List Bool)) :
    (joins xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [joins]
  | cons x xs ih =>
    rw [joins,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,Nat.add_comm]
    exact congrArg (·+ys.length) ih

theorem pieces (n k : Nat) :
    Prism.tree (n+k) ⊆ joins (Prism.tree n) (Prism.tree k) := by
  intro ys h
  obtain ⟨s,rfl⟩ := Prism.tree_iff.mp h
  rw [joins,List.mem_flatMap,Gloss.split_tape]
  exact ⟨_,Prism.tree_iff.mpr ⟨s,rfl⟩,List.mem_map_of_mem
    (Prism.tree_iff.mpr ⟨run s n,rfl⟩)⟩

theorem product (n k : Nat) :
    (Prism.tree (n+k)).length≤(Prism.tree n).length*(Prism.tree k).length := by
  rw [←join_size]
  exact (Prism.unique _).length_le_of_subset (pieces _ _)

theorem iterate (n k : Nat) :
    (Prism.tree (n*k)).length≤(Prism.tree n).length^k := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.pow_zero];exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.mul_succ,Nat.pow_succ]
    exact Nat.le_trans (product _ _) (Nat.mul_le_mul_right _ ih)

theorem cover (n : Nat) : Prism.tree n ⊆ eye.full n :=
  fun _ h => eye.captures begins checked (physical h) (Prism.width h)

theorem exponential (n : Nat) : 10^n*(Prism.tree n).length≤14*17^n :=
  Nat.le_trans (Nat.mul_le_mul_left _ ((Prism.unique n).length_le_of_subset (cover n)))
    (safe n)

theorem priced (n C : Nat) : 10^n*(Gloss.dictionary n C).length≤14*17^n := by
  have a : Gloss.dictionary n C ⊆ Prism.tree n := by
    intro xs h
    exact Prism.tree_iff.mpr ⟨_,(Gloss.sound h).1⟩
  exact Nat.le_trans (Nat.mul_le_mul_left _ ((Gloss.unique _ _).length_le_of_subset a))
    (exponential n)

#print axioms product
#print axioms iterate
#print axioms cover
#print axioms exponential
#print axioms priced
end LangtonsAnt.Pigment.Calyx
