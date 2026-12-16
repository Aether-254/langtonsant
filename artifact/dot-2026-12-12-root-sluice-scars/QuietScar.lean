import QuietOffset

/-!
# Permanent white-to-black final visits and bounded offsets

A scar is a query which is white at the time of the query and
whose position is never queried later. Its position remains
black forever starting one transition later. Existence among a
fixed finite set of timestamps is equivalent to arbitrarily
long exposures among those timestamps.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Scars
open Pigment.Ledger (Covered model)
open Pigment.Prism (tree)
open Start (peak)

def Scar (s : State) (j : Nat) :=
  readColor s j=false ∧ ∀ k, j<k → (run s k).pos≠(run s j).pos

variable {s : State} {a j K n W : Nat}

theorem all_widths : Scar s j ↔ ∀ W, Exposed s j W := by
  constructor
  · exact fun h _ => ⟨h.1,fun k hk _ => h.2 k hk⟩
  · exact fun h => ⟨(h 0).1,fun k hk => (h k).2 k hk (by omega)⟩

theorem retained (hs : Scar s j) (hn : j<n) :
    (run s n).board (run s j).pos=true := by
  have he := stays (all_widths.mp hs (n-j-1))
  rwa [show j+(n-j-1)+1=n by omega] at he

theorem uniform {α : Type} (xs : List α) (P : α → Nat → Prop)
    (h : ∀ x∈xs, ∃ m, P x m) :
    ∃ K, ∀ x∈xs, ∃ m≤K, P x m := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨m,hm⟩ := h x (List.mem_cons_self ..)
    obtain ⟨K,hk⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    refine ⟨max m K,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|ht
    · exact ⟨m,by omega,hm⟩
    obtain ⟨i,hi,hp⟩ := hk y ht
    exact ⟨i,by omega,hp⟩

theorem missed (h : ¬∃ j≤K, Scar s j) :
    ∃ W, ∀ U≥W, ∀ j≤K, ¬Exposed s j U := by
  have hn : ∀ j∈List.range (K+1), ∃ m, ¬Exposed s j m := by
    intro j hj
    apply Classical.byContradiction
    intro he
    refine h ⟨j,Nat.le_of_lt_succ (List.mem_range.mp hj),all_widths.mpr ?_⟩
    exact fun m => Classical.byContradiction fun hm => he ⟨m,hm⟩
  obtain ⟨W,hw⟩ := uniform _ _ hn
  refine ⟨W,?_⟩
  intro U hu j hj he
  obtain ⟨m,hm,ht⟩ := hw j (List.mem_range.mpr (by omega))
  exact ht ⟨he.1,fun k hk hle => he.2 k hk (by omega)⟩

theorem permanent (s : State) (K : Nat) :
    (∃ j≤K, Scar s j) ↔ ∀ W, ∃ j≤K, Exposed s j W := by
  constructor
  · rintro ⟨j,hj,hs⟩ W
    exact ⟨j,hj,all_widths.mp hs W⟩
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨W,hw⟩ := missed hn
    obtain ⟨j,hj,he⟩ := h W
    exact hw W (Nat.le_refl _) j hj he

theorem cap (a K : Nat) :
    (∀ W, offset W a≤K) ↔
    ∀ f : FiniteState, Covered f a → ∃ j≤K, Scar f.toState j := by
  constructor
  · intro h f hc
    apply (permanent _ _).mpr
    intro W
    obtain ⟨j,hj,he⟩ := (budget (by omega : 0<W+a+1) (by omega : a≤W+a+1)).mp
      (h _) f hc
    exact ⟨j,hj,he.1,fun k hk hu => he.2 k hk (by omega)⟩
  · intro h
    apply (horizon K a).mpr
    intro W hW ha
    apply (budget hW ha).mpr
    intro f hc
    exact (permanent _ _).mp (h f hc) W

theorem dictionary (a K : Nat) :
    (∀ W, offset W a≤K) ↔
    ∀ x∈tree a, ∃ j≤K, Scar (model x).toState j := by
  constructor
  · exact fun h _ hx => (cap a K).mp h _ (Exact.model_initial hx).2.2.1
  · intro h
    apply (horizon K a).mpr
    intro W hW ha
    apply (model_bound hW ha).mpr
    exact fun _ hx => (permanent _ _).mp (h _ hx) W

theorem canonical (a : Nat) :
    Bounded a ↔ ∀ x∈tree a, ∃ j, Scar (model x).toState j := by
  rw [ceiling]
  constructor
  · rintro ⟨K,h⟩ x hx
    obtain ⟨j,_,hs⟩ := (dictionary a K).mp h x hx
    exact ⟨j,hs⟩
  · intro h
    obtain ⟨K,hk⟩ := uniform _ _ h
    exact ⟨K,(dictionary a K).mpr hk⟩

theorem bounded (a : Nat) :
    Bounded a ↔ ∀ f : FiniteState, Covered f a → ∃ j, Scar f.toState j := by
  constructor
  · intro h f hc
    obtain ⟨K,hk⟩ := (ceiling a).mp h
    obtain ⟨j,_,hs⟩ := (cap a K).mp hk f hc
    exact ⟨j,hs⟩
  · intro h
    exact (canonical a).mpr (fun _ hx => h _ (Exact.model_initial hx).2.2.1)

end LangtonsAnt.BlackCountBound.Sluice.Scars
