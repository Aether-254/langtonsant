import BasinReedRecord
import BasinReedAway
import SingleFlipReduction

/-!
# Axial-cap classification, reduced to two signed cofinal obstructions

The reduction is exact for w=10 and 11. The stronger local barriers
suffice at any finite depths, which need not coincide. The barriers
are explicit hypotheses: no finite table for these widths is invoked.
-/
namespace LangtonsAnt.Basin.Reed
open Grid

def Classifies (w : Nat) : Prop :=
  ∀ {s : State}, FiniteSupport s.board → (Tail s w ↔ EventuallyStandard s)

variable {s : State} {w u v : Nat} {F : List Point}

theorem Cap.standard (ht : Cap s w) (hw : w≤11) (hf : FiniteSupport s.board)
    (none : ∀ q, NoRecords w q) : EventuallyStandard s := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,q,_,_,h|h⟩ := (ht.records_iff hw hf).mp hn
  · exact none q (finiteSupport_rotate hf r) (ht.rotate r) h
  exact none (!q) (finiteSupport_rotate (finiteSupport_rotate hf r) _)
    ((ht.rotate r).rotate _) h

theorem no_records_iff (lo : 10≤w) (hi : w≤11) :
    (∀ q, NoRecords w q) ↔ Classifies w := by
  constructor
  · intro hn s hf
    refine ⟨?_,fun hs => standard_tail hs lo⟩
    rintro ⟨T,ht⟩
    exact EventuallyStandard.of_run (ht.standard hi (finiteSupport_run _ hf T) hn)
  intro hc q s hf ht h
  exact h.nonstandard ((hc hf).mp ⟨0,ht⟩)

theorem classify (lo : 10≤w) (hi : w≤11)
    (lower : Rebound w u false) (upper : Rebound w v true) : Classifies w := by
  apply (no_records_iff lo hi).mp
  intro q
  cases q
  · exact lower.no_records
  exact upper.no_records

theorem Classifies.away (h : Classifies w) (hf : FiniteSupport s.board) :
    Away s w F ↔ EventuallyStandard s :=
  away_iff.trans (h hf)

theorem Classifies.nonstandard (h : Classifies w) (hf : FiniteSupport s.board) :
    ¬EventuallyStandard s ↔
    ∀ (F : List Point) (T : Nat), ∃ i j, T≤i ∧ i<j ∧ (run s i).pos∉F ∧
      (run s j).pos∉F ∧ Cape.Apart (w+1) (run s i).pos (run s j).pos := by
  rw [←h hf]
  exact outside_iff

theorem ten (lower : Rebound 10 u false) (upper : Rebound 10 v true)
    (hf : FiniteSupport s.board) :
    (∃ T, ∀ i j, T≤i → T≤j → ¬Cape.Apart 11 (run s i).pos (run s j).pos) ↔
      EventuallyStandard s :=
  (tail_iff (w:=10)).symm.trans (classify (by decide) (by decide) lower upper hf)

theorem eleven (lower : Rebound 11 u false) (upper : Rebound 11 v true)
    (hf : FiniteSupport s.board) :
    (∃ T, ∀ i j, T≤i → T≤j → ¬Cape.Apart 12 (run s i).pos (run s j).pos) ↔
      EventuallyStandard s :=
  (tail_iff (w:=11)).symm.trans (classify (by decide) (by decide) lower upper hf)

end LangtonsAnt.Basin.Reed
