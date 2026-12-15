import ReedFinite

/-!
# Labeled graph, Büchi and Muller special cases
-/
namespace LangtonsAnt.Pigment.Reed
open Chronicle Strata
set_option maxHeartbeats 1000000
variable {α : Type}

abbrev Edges (α : Type) := α → Bool → α → Prop

def labels (edge : Edges α) : Family := fun x =>
  ∃ u : Nat → α, ∀ i, edge (u i) (x i) (u (i+1))

def graph (edge : Edges α) : Observer α :=
  ⟨fun _ => True,edge,fun _ _ => True⟩

theorem no_graph (edge : Edges α) (pool : List α) (cover : ∀ u, u∈pool) :
    labels edge≠Physical := by
  have a : labels edge=(graph edge).accepts := by
    funext x
    simp [labels,Observer.accepts,graph,Observer.Trace]
  rw [a]
  exact (graph edge).not_physical (fun _ _ => Iff.rfl) pool cover

def infinitely (u : Nat → α) (P : α → Prop) := ∀ n, ∃ i≥n, P (u i)

theorem forever (u : Nat → α) (P : α → Prop) :
    infinitely u P ↔ infinitely (cut u) P := by
  constructor
  · intro a n
    obtain ⟨i,h,z⟩ := a (n+1)
    cases i with
    | zero => omega
    | succ k => exact ⟨k,by omega,z⟩
  intro a n
  obtain ⟨i,h,z⟩ := a n
  exact ⟨i+1,by omega,z⟩

def buchi (start : α → Prop) (edge : Edges α) (P : α → Prop) : Observer α :=
  ⟨start,edge,fun u _ => infinitely u P⟩

def muller (start : α → Prop) (edge : Edges α) (P : (α → Prop) → Prop) : Observer α :=
  ⟨start,edge,fun u _ => P (fun s => infinitely u (·=s))⟩

theorem buchi_tail (start : α → Prop) (edge : Edges α) (P : α → Prop) :
    (buchi start edge P).Tail := fun _ _ => forever _ _

theorem muller_tail (start : α → Prop) (edge : Edges α) (P : (α → Prop) → Prop) :
    (muller start edge P).Tail := by
  intro u _
  change P (fun s => infinitely u (·=s)) ↔ P (fun s => infinitely (cut u) (·=s))
  exact iff_of_eq (congrArg P (funext fun _ => propext (forever _ _)))

theorem no_buchi (start : α → Prop) (edge : Edges α) (P : α → Prop)
    (pool : List α) (cover : ∀ u, u∈pool) :
    (buchi start edge P).accepts≠Physical ∧ (buchi start edge P).accepts≠Bounded :=
  ⟨Observer.not_physical _ (buchi_tail _ _ _) pool cover,
    Observer.not_bounded _ (buchi_tail _ _ _) pool cover⟩

theorem no_muller (start : α → Prop) (edge : Edges α) (P : (α → Prop) → Prop)
    (pool : List α) (cover : ∀ u, u∈pool) :
    (muller start edge P).accepts≠Physical ∧ (muller start edge P).accepts≠Bounded :=
  ⟨Observer.not_physical _ (muller_tail _ _ _) pool cover,
    Observer.not_bounded _ (muller_tail _ _ _) pool cover⟩

#print axioms no_graph
#print axioms forever
#print axioms buchi_tail
#print axioms muller_tail
#print axioms no_buchi
#print axioms no_muller
end LangtonsAnt.Pigment.Reed
