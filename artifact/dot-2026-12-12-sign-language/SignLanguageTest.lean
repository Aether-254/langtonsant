import SignLanguageMargin

/-!
# A finite model test and the one-step slice

The test evaluates the recovered model, not an unobserved ambient
board. The earlier deadline transfers to an observed state only if a
large enough Soon promise is already available.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Pigment BlackCountBound
open BlackCountBound.Lexicon (count)

variable {s t : State} {M N T n a b : Nat} {w u : List Bool}

def ready (N : Nat) (w : List Bool) :=
  (Ledger.model w).black.all fun p => (Trim.visits (base w) N).contains p

theorem ready_iff (hw : w∈Prism.tree M) : ready N w=true ↔ Soon (base w) N := by
  simp only [ready,List.all_eq_true,List.contains_iff_mem]
  constructor
  · exact fun h p hp => h p (of_decide_eq_true hp.2)
  intro h p hp
  obtain ⟨k,_,he⟩ := (build hw).2 p hp
  exact h p ⟨⟨k,he⟩,decide_eq_true hp⟩

theorem test (h : N≤M) (hw : w∈Prism.tree M) :
    w∈stratum N M ↔ ready N w=false := by
  rw [canonical h hw,Slice,and_iff_right (soon hw),←ready_iff hw]
  simp

theorem promised (hs : Soon s M) :
    ready N (Ledger.tape s M)=true ↔ Soon s N :=
  (ready_iff (listed s M)).trans (Match.same (predict_iff.mp hs)).symm

theorem unvisited : (run s N).pos∉Trim.visits s N ↔ Ledger.First s N := by
  constructor
  · exact fun h i hi he => h (visit_iff.mpr ⟨i,hi,he⟩)
  intro h he
  obtain ⟨i,hi,hh⟩ := visit_iff.mp he
  exact h i hi hh

theorem fresh_black : Slice s N (N+1) ↔
    Soon s (N+1) ∧ Ledger.First s N ∧ readColor s N=true := by
  constructor
  · rintro ⟨hs,hh⟩
    have hm : ∃ p, Used s p ∧ p∉Trim.visits s N := by
      apply Classical.byContradiction
      intro hx
      exact hh fun p hp => Classical.byContradiction fun he => hx ⟨p,hp,he⟩
    obtain ⟨p,hp,hx⟩ := hm
    obtain ⟨k,hk,rfl⟩ := visit_iff.mp (hs p hp)
    have hu : k=N := Nat.le_antisymm (by omega)
      (Nat.le_of_not_gt fun he => hx (visit_iff.mpr ⟨k,he,rfl⟩))
    rw [hu] at hp hx
    exact ⟨hs,unvisited.mp hx,by rw [readColor,unchanged hx];exact hp.2⟩
  rintro ⟨hs,hf,he⟩
  have hh := unvisited.mpr hf
  rw [readColor,unchanged hh] at he
  exact ⟨hs,fun h => hh (h _ ⟨⟨N,rfl⟩,he⟩)⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Language
