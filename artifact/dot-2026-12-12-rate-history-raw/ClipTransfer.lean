import ClipDetector

/-!
# One uniform late threshold and a necessary all-window rate
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

variable {s : State} {z : Box}

theorem late_raw (proof : Ribbon.Routes) (hz : Legit s z) :
    ∃ H, ∀ p t, H≤t → ∀ j n, Ribbon.budget (miss s p t j n)≤n →
      ∃ r, Outcome s z p t j n (miss s p t j n) r ∧ MatchFrom s p t j r := by
  obtain ⟨H,h⟩ := late s z
  refine ⟨H,fun p t ht j n hn => ?_⟩
  obtain ⟨hb,he⟩ := h p t ht
  have hx : miss s (hull p z) t j n=miss s p t j n := he _ _
  obtain ⟨r,hr⟩ := detect proof hz (Nat.le_of_eq hx) hn
  exact ⟨r,hr,fun i hi => by rw [←hb];exact hr.clipped i hi⟩

/-- A convenient form for quantifying over all raw thresholds at once. -/
def Standard (s : State) := ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v

theorem Outcome.standard {p : Box} {t j n e r : Nat}
    (h : Outcome s z p t j n e r) : Standard s :=
  ⟨_,h.physical⟩

theorem rates (proof : Ribbon.Routes) (hz : Legit s z) (hs : ¬Standard s)
    (p : Box) (t j n : Nat) :
    let e := miss s p t j n+gap (anchor s) z
    n≤min (312*e+3017) (520*e+2440) := by
  have hx : ¬Ribbon.budget (miss s p t j n+gap (anchor s) z)≤n := by
    intro he
    obtain ⟨_,hr⟩ := raw proof hz p t j n he
    exact hs hr.standard
  unfold Ribbon.budget at hx
  dsimp only
  omega

theorem late_rates (proof : Ribbon.Routes) (hz : Legit s z) (hs : ¬Standard s) :
    ∃ H, ∀ p t, H≤t → ∀ j n,
      n≤min (312*miss s p t j n+3017) (520*miss s p t j n+2440) := by
  obtain ⟨H,h⟩ := late_raw proof hz
  refine ⟨H,fun p t ht j n => ?_⟩
  have hx : ¬Ribbon.budget (miss s p t j n)≤n := by
    intro he
    obtain ⟨_,hr,_⟩ := h p t ht j n he
    exact hs hr.standard
  unfold Ribbon.budget at hx
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.late_raw
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Outcome.standard
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.rates
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.late_rates
