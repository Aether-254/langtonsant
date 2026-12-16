import QuietHuePoly

/-!
# A tape determines the query equivalence relation

Use any representative with the same read word, for example the
north-facing Ledger model. The physical clock and position of
each query may change, but which queries name the same site does
not. The tests below use the half-open set of query times only.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMarks
open Pigment
open Pigment.Ledger (model tape)

abbrev Word := List Bool

def replay (w : Word) := (model w).toState

def Pattern (s t : State) (n : Nat) :=
  ∀ i, i<n → ∀ j, j<n →
    ((run s i).pos=(run s j).pos ↔ (run t i).pos=(run t j).pos)

def visits (w : Word) (j : Nat) :=
  (List.range w.length).filter fun i => decide ((run (replay w) i).pos=(run (replay w) j).pos)

def firstAt (w : Word) (j : Nat) :=
  decide (j<w.length) && (visits w j).all fun i => decide (j≤i)

def lastAt (w : Word) (j : Nat) :=
  decide (j<w.length) && (visits w j).all fun i => decide (i≤j)

variable {s t : State} {n j i : Nat} {w : Word}

theorem physical (s : State) (n : Nat) : tape s n∈Prism.tree n :=
  Prism.tree_iff.mpr ⟨s,rfl⟩

theorem recovery (s : State) (n : Nat) : Pattern (replay (tape s n)) s n := by
  have hh := Ledger.tape_eq.mp (Gloss.sound (physical s n)).1
  exact fun _ hi _ hj => Chronicle.collisions hh (by omega) (by omega)

theorem listed (h : Pattern (replay w) s n) (hw : w.length=n) (hj : j<n) :
    i∈visits w j ↔ i<n ∧ (run s i).pos=(run s j).pos := by
  simp only [visits,List.mem_filter,List.mem_range,hw,decide_eq_true_eq]
  exact and_congr_right (fun hi => h i hi j hj)

theorem first (h : Pattern (replay w) s n) (hw : w.length=n) :
    firstAt w j=true ↔ j<n ∧ ∀ i, i<j → (run s i).pos≠(run s j).pos := by
  simp only [firstAt,Bool.and_eq_true,decide_eq_true_eq,hw,List.all_eq_true]
  constructor
  · rintro ⟨hj,he⟩
    exact ⟨hj,fun i hi hx =>
      (Nat.not_le_of_lt hi) (he i ((listed h hw hj).mpr ⟨by omega,hx⟩))⟩
  rintro ⟨hj,he⟩
  refine ⟨hj,?_⟩
  intro i hi
  have := (listed h hw hj).mp hi
  exact Nat.le_of_not_lt (fun hx => he i hx this.2)

theorem last (h : Pattern (replay w) s n) (hw : w.length=n) :
    lastAt w j=true ↔ j<n ∧ ∀ i, i<n → j<i → (run s i).pos≠(run s j).pos := by
  simp only [lastAt,Bool.and_eq_true,decide_eq_true_eq,hw,List.all_eq_true]
  constructor
  · rintro ⟨hj,he⟩
    exact ⟨hj,fun i hi hu hx =>
      (Nat.not_le_of_lt hu) (he i ((listed h hw hj).mpr ⟨hi,hx⟩))⟩
  rintro ⟨hj,he⟩
  refine ⟨hj,?_⟩
  intro i hi
  have := (listed h hw hj).mp hi
  exact Nat.le_of_not_lt (fun hx => he i this.1 hx this.2)

end LangtonsAnt.BlackCountBound.Sluice.HueMarks
