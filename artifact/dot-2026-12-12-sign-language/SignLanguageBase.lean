import SignTraceBridge

/-!
# Every legal word has a canonical Soon realization

A horizon N counts the reads 0,…,N−1. A Soon N realization has
already queried all initially black sites it will ever query. Its
ambient board need not be finite or uniquely specified. The canonical
finite model contains only the black first discoveries.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound
open BlackCountBound.Lexicon (count)

variable {s t : State} {M N T n a b : Nat} {w u : List Bool}

def base (w : List Bool) := (Ledger.model w).toState

theorem listed (s : State) (N : Nat) : Ledger.tape s N∈Prism.tree N :=
  Prism.tree_iff.mpr ⟨s,rfl⟩

theorem covered {f : FiniteState} (h : Ledger.Covered f N) : Soon f.toState N :=
  fun p hp => Trim.visit_iff.mpr (h p (of_decide_eq_true hp.2))

theorem build (h : w∈Prism.tree N) :
    Ledger.tape (base w) N=w ∧ Ledger.Covered (Ledger.model w) N := by
  obtain ⟨f,_,rfl⟩ := Gloss.at_most.mp h
  have hh := Ledger.least f N
  exact ⟨Ledger.tape_eq.mpr hh.1,hh.2.2⟩

theorem soon (h : w∈Prism.tree N) : Soon (base w) N := covered (build h).2

theorem language : w∈Prism.tree N ↔ ∃ s, Soon s N ∧ Ledger.tape s N=w :=
  ⟨fun h => ⟨base w,soon h,(build h).1⟩,fun ⟨_,_,he⟩ => Prism.tree_iff.mpr ⟨_,he⟩⟩

theorem reads (hs : Soon s N) (ht : Soon t N)
    (hw : Ledger.tape s N=Ledger.tape t N) (i : Nat) :
    readColor s i=readColor t i :=
  (tape_code N).same s t hs ht hw i

theorem predicted (hs : Soon s N) (i : Nat) :
    readColor s i=readColor (base (Ledger.tape s N)) i :=
  reads hs (soon (listed s N)) (build (listed s N)).1.symm i

theorem posed (hs : Soon s N) (ht : Soon t N)
    (hw : Ledger.tape s N=Ledger.tape t N) (i : Nat) :
    (run (Focus.north s) i).pos=(run (Focus.north t) i).pos ∧
    (run (Focus.north s) i).dir=(run (Focus.north t) i).dir := by
  apply prefix_pose ((north_zero s).1.trans (north_zero t).1.symm)
    ((north_zero s).2.trans (north_zero t).2.symm) _ i (Nat.le_refl _)
  intro k _
  simp only [Focus.north,normalize_readColor,reads hs ht hw k]

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
