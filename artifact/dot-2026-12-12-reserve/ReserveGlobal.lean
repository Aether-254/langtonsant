import ReservePath

/-!
# Closure of exact-count languages and the omission problem

A single cap only tests the required number of spare sites above
each minimum. Testing every cap characterizes infinitely many
omitted sites on every finite-support trajectory.
-/
namespace LangtonsAnt.Pigment.Reserve
open Strata Ledger
set_option maxHeartbeats 0
variable {s : State} {C d k : Nat} {x : Stream}

theorem filled (C : Nat) : Closed (Exact C) ↔ ∀ x, Cap C x → Exact C x := by
  unfold Closed
  rw [exact_closure]
  constructor
  · intro e x a
    rwa [←e]
  intro h
  funext x
  apply propext
  refine ⟨h x,?_⟩
  rintro ⟨f,_,_,u,e⟩
  exact ⟨f,Nat.le_of_eq u,e⟩

theorem closed_iff (C : Nat) :
    Closed (Exact C) ↔ ∀ d≤C, ∀ s : State, Minimal d (readColor s) → Room s (C-d) := by
  rw [filled]
  constructor
  · intro h d l s a
    exact ((interval a).mp (h _ (increase l a.1))).2
  intro h x a
  obtain ⟨d,l,m⟩ := cheapest a
  obtain ⟨f,_,rfl⟩ := a
  exact (interval (s:=f.toState) m).mpr ⟨l,h d l _ m⟩

theorem down (u : k≤C) (h : Closed (Exact C)) : Closed (Exact k) := by
  apply (closed_iff k).mpr
  intro d l s m
  exact smaller ((closed_iff C).mp h d (Nat.le_trans l u) _ m) (by omega)

theorem eventually_iff :
    (∀ k, ∃ C≥k, Closed (Exact C)) ↔ ∀ C, Closed (Exact C) := by
  constructor
  · intro h k
    obtain ⟨_,u,g⟩ := h k
    exact down u g
  exact fun h k => ⟨k,Nat.le_refl _,h k⟩

theorem all_closed :
    (∀ C, Closed (Exact C)) ↔ ∀ s : State, FiniteSupport s.board → Infinite s := by
  constructor
  · intro h s a
    obtain ⟨f,rfl⟩ := finiteSupport_representable s a
    obtain ⟨d,_,m⟩ := cheapest (x:=trace f) (C:=f.black.length) ⟨f,Nat.le_refl _,rfl⟩
    apply (above m).mp
    exact fun C l => (filled C).mp (h C) _ (increase l m.1)
  intro h C
  apply (filled C).mpr
  intro x a
  obtain ⟨d,l,m⟩ := cheapest a
  obtain ⟨f,_,rfl⟩ := a
  exact (above (s:=f.toState) m).mpr (h _ f.finiteSupport) C l

theorem cofinite_iff :
    (∃ C, ¬Closed (Exact C)) ↔
      ∃ s : State, FiniteSupport s.board ∧
        ∃ xs : List Point, ∀ p, p∉xs → ∃ i, (run s i).pos=p := by
  constructor
  · rintro ⟨C,h⟩
    apply Classical.byContradiction
    intro b
    apply h
    refine all_closed.mpr ?_ C
    intro s a xs
    apply Classical.byContradiction
    intro z
    refine b ⟨s,a,xs,?_⟩
    intro p u
    apply Classical.byContradiction
    intro never
    exact z ⟨p,u,fun i e => never ⟨i,e⟩⟩
  rintro ⟨s,a,xs,h⟩
  apply Classical.byContradiction
  intro b
  have global : ∀ C, Closed (Exact C) :=
    fun C => Classical.byContradiction (fun g => b ⟨C,g⟩)
  obtain ⟨p,u,z⟩ := all_closed.mp global s a xs
  obtain ⟨i,e⟩ := h p u
  exact z i e

#print axioms filled
#print axioms closed_iff
#print axioms down
#print axioms eventually_iff
#print axioms all_closed
#print axioms cofinite_iff
end LangtonsAnt.Pigment.Reserve
