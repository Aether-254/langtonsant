import ClipTest

/-!
# Applying the legitimate-observer rule and transferring back to the raw clock
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

variable {s : State} {z p : Box} {t j n e r : Nat}

theorem remove (h : MatchFrom s (hull p z) t j r)
    {v : Point} (hh : StandardHighwayFrom s (t+r+426) v) :
    MatchFrom s p t j (r+529) := by
  intro i hi
  have he := h.clock.includes hh.1 (by decide) (hull_left p z) (t:=t+i) (by omega)
  rw [he]
  exact h i (by omega)

theorem detect (proof : Ribbon.Routes) (hz : Legit s z)
    (he : miss s (hull p z) t j n≤e) (hn : Ribbon.budget e≤n) :
    ∃ r, Outcome s z p t j n e r := by
  have hm := Ribbon.budget_mono he
  have hg := Nat.le_trans hm hn
  rw [miss_eq] at hg
  obtain ⟨r,hr,ha,hc,v,hv,hh⟩ := Ribbon.budget_tail proof (legal hz p) hg
  have hx : MatchFrom s (hull p z) t j r := hc
  exact ⟨r,hn,Nat.le_trans hr hm,ha,hx,⟨v,hv,hh⟩,remove hx hh⟩

theorem targeted (proof : Ribbon.Routes) (hz : Legit s z)
    (p : Box) (t j n : Nat)
    (hn : Ribbon.budget (miss s p t j n+
      loss true s z p (fun i => Ribbon.pulse (j+i)) t n)≤n) :
    ∃ r, Outcome s z p t j n (miss s p t j n+
      loss true s z p (fun i => Ribbon.pulse (j+i)) t n) r :=
  detect proof hz (excess _ _ _ _ _ _) hn

theorem raw (proof : Ribbon.Routes) (hz : Legit s z) (p : Box) (t j n : Nat)
    (hn : Ribbon.budget (miss s p t j n+gap (anchor s) z)≤n) :
    ∃ r, Outcome s z p t j n (miss s p t j n+gap (anchor s) z) r :=
  detect proof hz (total _ _ _ _ _ _) hn

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.remove
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.detect
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.targeted
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.raw
