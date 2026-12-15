import ChronicleCost

/-!
# Finite initial support corresponds to eventually white chronology

The statement concerns the existence of a finite realizing board.
Unvisited black cells on some other realization are not constrained.
-/
namespace LangtonsAnt.Pigment.Chronicle
open Strata Ledger
set_option maxHeartbeats 0
variable {x y z : Stream} {m n C : Nat}

def Light (z : Stream) := ∃ n, ∀ i≥n, z i=false

def Cheap : Family := fun x => ∃ C, Cap C x

def Heavy : Family := fun x => Physical x ∧ ¬Cheap x

theorem charge_mono (z : Stream) (l : m≤n) : charge z m≤charge z n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [charge_step];omega

theorem exact_tail (a : ∀ i≥n, z i=false) : Weight z (charge z n) := by
  refine ⟨?_,n,rfl⟩
  intro k
  rcases Nat.le_total k n with l|l
  · exact charge_mono _ l
  induction l with
  | refl => exact Nat.le_refl _
  | @step k l ih =>
    rw [charge_step,a k l]
    exact ih

theorem last (a : Weight z C) : Light z := by
  obtain ⟨u,n,e⟩ := a
  refine ⟨n,?_⟩
  intro i l
  have h := charge_mono z l
  have b := u (i+1)
  rw [charge_step] at b
  split at b
  · omega
  rename_i g
  exact Bool.eq_false_iff.mpr g

theorem finite (z : Stream) : Cheap (expand z) ↔ Light z := by
  constructor
  · rintro ⟨_,a⟩
    obtain ⟨_,_,h⟩ := cheapest a
    exact last ((minimum _ _).mp h)
  rintro ⟨n,a⟩
  exact ⟨_,((minimum _ _).mpr (exact_tail a)).1⟩

theorem finite_iff (a : Physical x) : Cheap x ↔ Light (unpack x) := by
  have u := finite (unpack x)
  rwa [reassemble a] at u

theorem exhaustive :
    HighwayConjecture ↔ ∀ z, Light z → Standard (expand z) := by
  constructor
  · intro h z u
    obtain ⟨_,g⟩ := (finite z).mpr u
    exact direct h g
  intro h
  apply isolated_reduction.mpr
  intro d x g
  have a : Physical x := by
    obtain ⟨f,_,rfl⟩ := g.1
    exact ⟨f.toState,rfl⟩
  have b := h (unpack x) ((finite_iff a).mp ⟨d,g.1⟩)
  rwa [reassemble a] at b

theorem heavy_dense : closure Heavy=Physical := by
  funext x
  apply propext
  constructor
  · intro h
    apply physical_iff.mpr
    intro n
    obtain ⟨_,⟨⟨s,rfl⟩,_⟩,a⟩ := h n
    exact valid_of_near a
  intro g n
  let z : Stream := fun i => if i<n then unpack x i else true
  have u : Near z (unpack x) n := fun i l => ite_eq_left l
  have b := causal u
  rw [reassemble g] at b
  refine ⟨expand z,⟨physical z,?_⟩,b⟩
  intro a
  obtain ⟨m,v⟩ := (finite z).mp a
  have e := v (m+n) (Nat.le_add_right _ _)
  simp only [z,ite_eq_right (by omega : ¬m+n<n),Bool.true_eq_false] at e

#print axioms exact_tail
#print axioms last
#print axioms finite
#print axioms finite_iff
#print axioms exhaustive
#print axioms heavy_dense
end LangtonsAnt.Pigment.Chronicle
