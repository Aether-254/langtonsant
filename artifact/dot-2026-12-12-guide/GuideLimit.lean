import GuideRevision

/-!
# Eventual exactness without a settling deadline

No cap is used by the learner. A full-history statement starts at
some unspecified finite cut, after the last active initial mark
has been identified. Earlier answers may subsequently be retracted.
-/
namespace LangtonsAnt.Pigment.Guide
open Ledger
set_option maxHeartbeats 0
variable {r : Check} {f : FiniteState} {n k : Nat} {a : Pair}

def Correct (s : State) : Option Pair → Prop
  | none => ¬ Guide.Exists s
  | some a => Earliest s a

def Settles {α : Type} (xs : Nat → α) (x : α) : Prop :=
  ∃ n, ∀ k≥n, xs k=x

theorem identified_after (f : FiniteState) :
    ∃ n, ∀ k≥n, EqualReads (draft f k).toState f.toState := by
  obtain ⟨n,h,e⟩ := identified f
  exact ⟨n,fun k l => by rw [e k l]; exact h⟩

theorem exact_at (e : Accurate r) (m : Reduced)
    (q : EqualReads (draft f n).toState f.toState) :
    view r f n=some a ↔ Earliest f.toState a ∧ Fits n a := by
  rw [observe_eq,found (r:=r) e m,same_min q]

theorem positive (e : Accurate r) (m : Reduced) (h : Earliest f.toState a) :
    Settles (view r f) (some a) := by
  obtain ⟨n,u⟩ := identified_after f
  refine ⟨n+a.1+a.2,?_⟩
  intro k l
  exact (exact_at (r:=r) e m (u k (by omega))).mpr ⟨h,by unfold Fits;omega⟩

theorem negative (e : Accurate r) (m : Reduced) (h : ¬ Guide.Exists f.toState) :
    Settles (view r f) none := by
  obtain ⟨n,u⟩ := identified_after f
  refine ⟨n,?_⟩
  intro k l
  cases b : view r f k with
  | none => rfl
  | some a =>
    exact (h ⟨a,((exact_at (r:=r) e m (u k l)).mp b).1.1⟩).elim

theorem limit (e : Accurate r) (m : Reduced) (f : FiniteState) :
    ∃ y, Correct f.toState y ∧ Settles (view r f) y := by
  by_cases q : Guide.Exists f.toState
  · obtain ⟨a,h⟩ := m _ q
    exact ⟨some a,h,positive e m h⟩
  exact ⟨none,q,negative e m q⟩

theorem Settles.unique {α : Type} {u : Nat → α} {x y : α}
    (h : Settles u x) (g : Settles u y) : x=y := by
  obtain ⟨n,v⟩ := h
  obtain ⟨k,w⟩ := g
  exact (v (n+k) (by omega)).symm.trans (w _ (by omega))

theorem characterize (e : Accurate r) (m : Reduced) (f : FiniteState) (y : Option Pair) :
    Settles (view r f) y ↔ Correct f.toState y := by
  constructor
  · intro h
    obtain ⟨z,u,g⟩ := limit (r:=r) e m f
    rwa [h.unique g]
  cases y with
  | none => exact negative e m
  | some a => exact positive e m

#print axioms exact_at
#print axioms positive
#print axioms negative
#print axioms limit
#print axioms characterize
end LangtonsAnt.Pigment.Guide
