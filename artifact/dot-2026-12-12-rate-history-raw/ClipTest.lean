import ClipPrice
import ClipSaturation
import RibbonHamming

/-!
# A typed finite test and its two distinct onset guarantees
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

/-- Phase j is in Ribbon coordinates: marks at 0,14,47,57 mod 104. -/
def miss (s : State) (p : Box) (t j n : Nat) :=
  count s p (fun i => Ribbon.pulse (j+i)) t n

/-- An exact record tail at the prescribed start and comparison phase.
Offset r need not be the earliest such offset. -/
def MatchFrom (s : State) (p : Box) (t j r : Nat) :=
  ∀ i≥r, bit s p (t+i)=true ↔ Ribbon.beat (j+i)

/-- r locates the protected, phase-zero sample. Its physical conclusion
precedes the end of the inspected window. The original observer's full
record conclusion is allowed 65 additional departures in the worst case. -/
structure Outcome (s : State) (z p : Box) (t j n e r : Nat) : Prop where
  budgeted : Ribbon.budget e≤n
  located : r+464≤Ribbon.budget e
  aligned : (j+r)%104=0
  clipped : MatchFrom s (hull p z) t j r
  physical : ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+r+426) v
  original : MatchFrom s p t j (r+529)

variable {s : State} {z p : Box} {t j n e r : Nat}

theorem miss_eq (s : State) (p : Box) (t j n : Nat) :
    miss s p t j n=Ribbon.errors s p.a p.b p.c p.d t j n := rfl

theorem MatchFrom.clock (h : MatchFrom s p t j r) :
    Clock s p (t+r+426) 104 := by
  intro b hb
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show t≤b by omega)
  rw [Bool.eq_iff_iff,Nat.add_assoc,h _ (by omega),h _ (by omega),Ribbon.beat,Ribbon.beat]
  omega

theorem Outcome.horizon (h : Outcome s z p t j n e r) :
    t+r+426<t+n ∧ t+(r+529)≤t+n+65 := by
  have hg := h.located
  have hh := h.budgeted
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.miss_eq
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.MatchFrom.clock
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Outcome.horizon
