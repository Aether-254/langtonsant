import ClipRecognition
import RibbonVerified

/-!
# Unconditional finite raw-observer tests on finite ink
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified

set_option Elab.async false

section
variable {s : State} {z p : Box} {t j n e r : Nat}

theorem detect (hz : Legit s z)
    (he : miss s (hull p z) t j n≤e) (hn : Ribbon.budget e≤n) :
    ∃ r, Outcome s z p t j n e r :=
  LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.detect Ribbon.routes_verified hz he hn

theorem targeted (hz : Legit s z)
    (p : Box) (t j n : Nat)
    (hn : Ribbon.budget (miss s p t j n+
      loss true s z p (fun i => Ribbon.pulse (j+i)) t n)≤n) :
    ∃ r, Outcome s z p t j n (miss s p t j n+
      loss true s z p (fun i => Ribbon.pulse (j+i)) t n) r :=
  LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.targeted Ribbon.routes_verified hz p t j n hn

theorem raw (hz : Legit s z) (p : Box) (t j n : Nat)
    (hn : Ribbon.budget (miss s p t j n+gap (anchor s) z)≤n) :
    ∃ r, Outcome s z p t j n (miss s p t j n+gap (anchor s) z) r :=
  LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.raw Ribbon.routes_verified hz p t j n hn

end

section
variable {s : State} {z : Box}

theorem late_raw (hz : Legit s z) :
    ∃ H, ∀ p t, H≤t → ∀ j n, Ribbon.budget (miss s p t j n)≤n →
      ∃ r, Outcome s z p t j n (miss s p t j n) r ∧ MatchFrom s p t j r :=
  LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.late_raw Ribbon.routes_verified hz

theorem rates (hz : Legit s z) (hs : ¬Standard s)
    (p : Box) (t j n : Nat) :
    let e := miss s p t j n+gap (anchor s) z
    n≤min (312*e+3017) (520*e+2440) :=
  LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.rates Ribbon.routes_verified hz hs p t j n

theorem late_rates (hz : Legit s z) (hs : ¬Standard s) :
    ∃ H, ∀ p t, H≤t → ∀ j n,
      n≤min (312*miss s p t j n+3017) (520*miss s p t j n+2440) :=
  LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.late_rates Ribbon.routes_verified hz hs

end

section
variable {s : State} {z p : Box} {t j : Nat}

theorem phase_iff (hz : Legit s z) (p : Box) (t j : Nat) :
    (∃ n, Ribbon.budget (miss s p t j n+gap (anchor s) z)≤n) ↔
      ∃ r, MatchFrom s p t j r :=
  LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.phase_iff Ribbon.routes_verified hz p t j

theorem fixed_box_iff (hz : Legit s z) (p : Box) (j : Nat) :
    (∀ A, ∃ t≥A, ∀ n, miss s p t j n=0) ↔ Standard s :=
  LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.fixed_box_iff Ribbon.routes_verified hz p j

end

section
variable {s : State} {z : Box}

theorem raw_iff (hz : Legit s z) :
    (∃ p t j n, Ribbon.budget (miss s p t j n+gap (anchor s) z)≤n) ↔
      Standard s :=
  LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.raw_iff Ribbon.routes_verified hz

theorem margin_iff (hs : FiniteSupport s.board) :
    (∀ C, ∃ p t j n, 312*miss s p t j n+C≤n) ↔ Standard s :=
  LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.margin_iff Ribbon.routes_verified hs

theorem near_iff (hs : FiniteSupport s.board) :
    (∀ c N, ∃ n≥N, ∃ p t j, c*miss s p t j n<n) ↔ Standard s :=
  LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.near_iff Ribbon.routes_verified hs

end

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified.detect
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified.targeted
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified.raw
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified.late_raw
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified.rates
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified.late_rates
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified.phase_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified.fixed_box_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified.raw_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified.margin_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Certified.near_iff
