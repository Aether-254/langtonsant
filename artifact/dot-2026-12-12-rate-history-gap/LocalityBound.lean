import LocalityLedger

/-!
# Uniform rejection counts on arbitrary noisy comparison windows
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

open Noisy Cost

variable {s : State} {w : Nat → Bool} {v : Point} {T U P t b : Nat}

theorem late_failures (hh : StandardHighwayFrom s T v) (hl : Locked s (anchor s) U P)
    (ht : U≤t+b) (p : Box) (w : Nat → Bool) (n : Nat) :
    failures w b n≤101*(errors s p w t (b+n+100)+2) := by
  have hg := collect hh hl ht p w n
  apply Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hg)
  apply stock_cap
  intro i hi
  exact Nat.le_trans (meter_mono _ _ _ _ _ (by omega)) (meter_cap _ _ _ _ _ _)

theorem failures_start (hh : StandardHighwayFrom s T v) (hl : Locked s (anchor s) U P)
    (t : Nat) (p : Box) (w : Nat → Bool) (n : Nat) :
    failures w 0 (n-100)≤(U-t)+101*(errors s p w t n+2) := by
  by_cases hn : n-100≤U-t
  · exact Nat.le_trans (Nat.le_trans (marks_le _ _) hn) (Nat.le_add_right _ _)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show U-t≤n-100 by omega)
  have h₁ := late_failures hh hl (b:=U-t) (t:=t) (by omega) p w k
  rw [show U-t+k+100=n by omega] at h₁
  have h₂ : failures w 0 (n-100)=failures w 0 (U-t)+failures w (U-t) k := by
    unfold failures
    rw [hk,marks_add]
    simp only [Nat.zero_add]
  rw [h₂]
  exact Nat.add_le_add (marks_le _ _) h₁

theorem aggregate (hh : StandardHighwayFrom s T v) :
    ∃ H, ∀ t p w n,
      failures w 0 (n-100)≤(H-t)+101*(errors s p w t n+2) := by
  obtain ⟨H,P,hl⟩ := lock ⟨T,104,v,by decide,hh.1⟩ (anchor s)
  exact ⟨H,failures_start hh hl⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.late_failures
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.failures_start
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.aggregate
