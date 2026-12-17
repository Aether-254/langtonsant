import SignRecallWord

/-!
# Separate cutoffs and age comparisons

Thresholds allows a different cutoff for each d. At a fixed d either
eventual implication suffices: a one-way Boolean change on a phase
can occur at most once. There is no such argument for increasing
integer ages without a fixed bound.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Recall

open Bilateral Bilateral.Active

variable {α : Type} {f : Nat → α} {s : State} {P T U B W d e i j k n r : Nat}

def Thresholds (f : Nat → α) (P : Nat) :=
  ∀ d, ∃ T, ∀ j, T≤j → (Seen f j d ↔ Seen f (j+P) d)

def Shrinks (f : Nat → α) (P : Nat) :=
  ∀ d, ∃ T, ∀ j, T≤j → Seen f j d → Seen f (j+P) d

def Grows (f : Nat → α) (P : Nat) :=
  ∀ d, ∃ T, ∀ j, T≤j → Seen f (j+P) d → Seen f j d

def Kept (f : Nat → α) (P n T : Nat) :=
  ∀ i j, T≤i → j-i<n → Prev f i j → f (i+P)=f (j+P)

theorem shrinks : Shrinks f P ↔ Thresholds f P := by
  constructor
  · intro h d
    obtain ⟨T,ht⟩ := h d
    exact Edge.stabilize (f:=fun j => Seen f j d) ht
  intro h d
  obtain ⟨T,ht⟩ := h d
  exact ⟨T,fun j hj => (ht j hj).mp⟩

theorem grows : Grows f P ↔ Thresholds f P := by
  constructor
  · intro h d
    obtain ⟨T,ht⟩ := h d
    obtain ⟨B,hb⟩ := Edge.stabilize (T:=T) (P:=P) (f:=fun j => ¬Seen f j d)
      (fun j hj hn hh => hn (ht j hj hh))
    refine ⟨max B T,?_⟩
    intro j hj
    exact ⟨fun he => Classical.byContradiction (fun hn => (hb j (by omega)).mpr hn he),
      ht j (by omega)⟩
  intro h d
  obtain ⟨T,ht⟩ := h d
  exact ⟨T,fun j hj => (ht j hj).mpr⟩

theorem Thresholds.through (h : Thresholds f P) (n : Nat) :
    ∃ T, ∀ j, T≤j → ∀ d, d≤n → (Seen f j d ↔ Seen f (j+P) d) := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro j hj d hd
    rw [show d=0 by omega]
    exact iff_of_false (empty _ _) (empty _ _)
  | succ n ih =>
    obtain ⟨B,hb⟩ := ih
    obtain ⟨T,ht⟩ := h (n+1)
    refine ⟨max T B,?_⟩
    intro j hj d hd
    by_cases he : d=n+1
    · rw [he]
      exact ht _ (by omega)
    exact hb j (by omega) _ (by omega)

theorem Kept.seen (h : Kept f P n T) (hj : T+d≤j) (hd : d<n)
    (he : Seen f j d) : Seen f (j+P) d := by
  obtain ⟨i,hi,hw⟩ := he.prev
  have ho := hi.order
  exact ⟨i+P,by omega,by omega,h i j (by omega) (by omega) hi⟩

theorem thresholds_iff : Thresholds f P ↔ ∀ n, ∃ T, Kept f P n T := by
  constructor
  · intro h n
    obtain ⟨T,ht⟩ := h.through n
    refine ⟨T,?_⟩
    intro i j hi hd he
    have := he.order
    exact (he.transfer (P:=P) (ht j (by omega) _ (by omega)).mp
      (ht j (by omega) _ (by omega)).mpr).same
  intro h
  apply shrinks.mp
  intro d
  obtain ⟨T,ht⟩ := h (d+1)
  exact ⟨T+d,fun _ hj => ht.seen hj (Nat.lt_succ_self _)⟩

theorem edge_local : Stable s P ↔ Thresholds (Edge.arc s) P := by
  rw [Edge.stable_iff, thresholds_iff]
  exact ⟨fun h n => let ⟨T,ht⟩ := h n
                    ⟨T,fun i j hi hd he => ht i j hi hd (edge.mp he)⟩,
         fun h n => let ⟨T,ht⟩ := h n
                    ⟨T,fun i j hi hd he => ht i j hi hd (edge.mpr he)⟩⟩

end LangtonsAnt.SignTrace.Grid.Local.Recall
