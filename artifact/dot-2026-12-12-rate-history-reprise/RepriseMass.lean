import RepriseFlux

/-!
# A drift-mass cap on discrepancies, uniform across arbitrary limits
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Cost

variable {s : State} {w : Nat → Bool} {v : Point} {T P U V j : Nat}

theorem Delay.weaken (h : Delay w U P) (hx : U≤V) : Delay w V P :=
  ⟨h.positive,h.pair,fun j hj => h.after j (Nat.le_trans hx hj)⟩

theorem panel_cap (hh : HighwayFrom s T P v) :
    ∃ U, ∀ w, Limit s w → ∀ j≥U, panel w P j≤mass v := by
  obtain ⟨U,_,_,he⟩ := event_schedule hh (anchor s).a (anchor s).b
    (anchor s).c (anchor s).d
  refine ⟨U,fun w hw j hj => ?_⟩
  obtain ⟨t,p,hr⟩ := hw (j+P)
  obtain ⟨hc,hg⟩ := hr.clamp
  have hi : Reads s (fronts s p 0) (t+j) (dropAt w j) P :=
    fun i h => (congrArg (bit s (fronts s p 0)) (Nat.add_assoc _ _ _)).trans
      (hg _ (by omega))
  have hm : tally s (anchor s) (t+j) P=mass v := by
    have hk := he (t+j) (by omega) 1
    rw [Nat.mul_one,Nat.one_mul] at hk
    exact hk
  rw [lose_exact s hc,tally_reads hi] at hm
  unfold panel
  omega

/-- Includes the exact transient count for every interval. No recurrence
or periodicity is assumed of the limit stream. -/
theorem drift_cap (hh : HighwayFrom s T P v) (hp : 0<P) :
    ∃ H, ∀ w, Limit s w → Delay w H P ∧
      ∀ j≥H, ∀ n, turns w P j n+panel w P j=panel w P (j+n) ∧
        turns w P j n+panel w P j≤mass v := by
  obtain ⟨U,hu⟩ := delay hh hp
  obtain ⟨V,hv⟩ := panel_cap hh
  refine ⟨max U V,fun w hw => ?_⟩
  have h := (hu w hw).weaken (V:=max U V) (by omega)
  refine ⟨h,fun j hj n => ⟨h.flux hj n,?_⟩⟩
  rw [h.flux hj n]
  exact hv w hw _ (by omega)

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Delay.weaken
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.panel_cap
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.drift_cap
