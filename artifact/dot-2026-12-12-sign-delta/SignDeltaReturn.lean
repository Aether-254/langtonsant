import SignDeltaTransient

/-!
# The exact obstruction at an individual finite-board snapshot

A black mark at a recurrent site excludes a finite deadline,
and with finite support this is the only obstruction.
-/

namespace LangtonsAnt.SignTrace.Delta

def Returns (s : State) (q : Point) := Recurrent (fun i => (run s i).pos) q

variable {s : State} {t i : Nat} {q : Point}

theorem eventual_miss (h : ¬Returns s q) : ∃ B, ∀ j, B≤j → (run s j).pos≠q := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro B
  apply Classical.byContradiction
  intro hx
  exact hn ⟨B,fun j hj he => hx ⟨j,hj,he⟩⟩

theorem white (h : FiniteAt s t) (hq : Returns s q) :
    (run s t).board q=false := by
  obtain ⟨D,hd⟩ := h
  obtain ⟨j,hj,he⟩ := hq D
  rw [←he]
  exact hd.clear j hj

theorem uniform (s : State) (X : List Point) :
    ∃ B, ∀ j, B≤j → (run s j).pos∈X → Returns s (run s j).pos := by
  induction X with
  | nil => exact ⟨0,by simp⟩
  | cons q X ih =>
    obtain ⟨B,hb⟩ := ih
    by_cases hq : Returns s q
    · refine ⟨B,?_⟩
      intro j hj hm
      rcases List.mem_cons.mp hm with he|hx
      · exact he.symm ▸ hq
      exact hb _ hj hx
    obtain ⟨C,hc⟩ := eventual_miss hq
    refine ⟨max B C,?_⟩
    intro j hj hm
    exact hb _ (by omega) ((List.mem_cons.mp hm).resolve_left (hc j (by omega)))

theorem snapshot (hf : FiniteSupport s.board) :
    FiniteAt s t ↔ ∀ q, Returns s q → (run s t).board q=false := by
  constructor
  · exact fun h q => white h
  intro hh
  obtain ⟨X,hX⟩ := finiteSupport_run s hf t
  obtain ⟨B,hb⟩ := uniform s X
  apply exists_iff.mpr
  refine ⟨B,?_⟩
  intro j hj
  apply Bool.eq_false_iff.mpr
  intro he
  exact Bool.false_ne_true ((hh _ (hb _ hj (hX _ he))).symm.trans he)

theorem across (ht : FiniteAt s t) (hi : FiniteAt s i) (hq : Returns s q) :
    (run s t).board q=(run s i).board q :=
  (white ht hq).trans (white hi hq).symm

theorem fails (ht : FiniteAt s t) :
    ¬FiniteAt s (t+1) ↔ Returns s (run s t).pos := by
  constructor
  · intro hn
    exact Classical.byContradiction (fun he =>
      hn ((pair_iff ht).mpr (eventual_miss he)))
  intro hr hh
  obtain ⟨B,hb⟩ := (pair_iff ht).mp hh
  obtain ⟨j,hj,he⟩ := hr B
  exact hb _ hj he

end LangtonsAnt.SignTrace.Delta
