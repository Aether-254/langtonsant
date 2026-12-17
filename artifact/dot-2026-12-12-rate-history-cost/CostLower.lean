import CostPanel

/-!
# A lower bound valid for every start and raw threshold tuple
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

open Wheel

variable {s : State} {p z : Box} {v : Point} {w : Nat → Bool} {T P U : Nat}

/-- One reference threshold; the test observer and its starting time can
vary without bound. -/
def Rate (s : State) (z : Box) (w : Nat → Bool) (P r : Nat) : Prop :=
  ∃ K, ∀ k, ∃ t p, Reads s p t w (P*k) ∧ gap p z≤k*r+K

/-- The upper construction uses an arbitrarily late *common* aligned
start and enlarges z. Only the test observer depends on k. -/
def OuterRate (s : State) (z : Box) (w : Nat → Bool) (P r : Nat) : Prop :=
  ∀ A, ∃ t≥A, ∃ K, ∀ k, ∃ p, Covers p z ∧ Reads s p t w (P*k) ∧ gap p z≤k*r+K

theorem OuterRate.relax {r : Nat} (h : OuterRate s z w P r) : Rate s z w P r := by
  obtain ⟨t,_,K,hm⟩ := h 0
  refine ⟨K,fun k => ?_⟩
  obtain ⟨p,_,he,hg⟩ := hm k
  exact ⟨t,p,he,hg⟩

theorem lag (s : State) (z : Box) (t n U : Nat) :
    tally s z (t+U) n≤tally s z t n+U := by
  have h := events_subwindow s z.a z.b z.c z.d (t:=t+U) (T:=t)
    (n:=n) (N:=n+U) (by omega) (by omega)
  change tally s z (t+U) n≤tally s z t (n+U) at h
  rw [tally_add] at h
  exact Nat.le_trans h (Nat.add_le_add_left (marks_le _ _) _)

theorem lower (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Member s w)
    (z : Box) :
    ∃ U, ∀ k t p, Reads s p t w (P*k) →
      k*mass v≤gap p z+k*marks w P+U := by
  obtain ⟨u,_,_,he⟩ := event_schedule hh z.a z.b z.c z.d
  refine ⟨u,fun k t p hg => ?_⟩
  have ht : tally s z (t+u) (P*k)=k*mass v := he _ (by omega) k
  have h₁ := lag s z t (P*k) u
  have h₂ := relative s p z t (P*k)
  rw [matched hh hp hw hg] at h₂
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.OuterRate.relax
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.lag
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.lower
