import CostLedger

/-!
# Exact raw price of the canonical clipped observer
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

open Grid

variable {s : State} {p z : Box} {T n : Nat} {w : Nat → Bool}

theorem baseline (s : State) (z : Box) (T n : Nat) :
    effective s z T n z=fronts s z T := by
  have h := expands s z T
  have g := growing s z (Nat.le_add_right T n)
  generalize ha : fronts s z T = a at h g ⊢
  generalize hb : fronts s z (T+n) = b at g ⊢
  rw [effective,ha,hb]
  cases a
  dsimp only [Covers] at h g
  simp only [clip,Box.mk.injEq]
  omega

theorem panel_ledger (h : Panel s z T n p) :
    gap p (fronts s z T)+tally s p T n=tally s z T n := by
  have ht := lose_exact s h.covers T n
  rw [defects_eq s h.covers (covers_self z),h.canonical,baseline] at ht
  omega

theorem panel_price (h : Panel s z T n p) :
    gap p z+tally s p T n=gap (fronts s z T) z+tally s z T n := by
  rw [add_gap h.1 (expands s z T)]
  have := panel_ledger h
  omega

theorem clipped_match (hp : Covers p z) (h : Reads s p T w n) :
    Reads s (effective s z T n p) T w n := by
  have he := representative s hp T n
  rw [readout,readout,List.map_inj_left] at he
  exact fun i hi => (he i (List.mem_range.mpr hi)).trans (h i hi)

theorem projection_panel (h : Projection s z T w) (n : Nat) :
    ∃ p, Panel s z T n p ∧ Reads s p T w n := by
  obtain ⟨hp,he⟩ := h.realize n
  exact ⟨_,effective_panel _ _ _ _ _,clipped_match hp he⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.baseline
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.panel_ledger
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.panel_price
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.clipped_match
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.projection_panel
