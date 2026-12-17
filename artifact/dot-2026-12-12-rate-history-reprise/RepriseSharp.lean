import RepriseMass

/-!
# Sharp drift-mass discrepancies arbitrarily late on a fixed orbit
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Cost Fit

variable {s : State} {v : Point} {T P : Nat}

theorem mask_before (s : State) (z : Box) (b : Nat) :
    (∀ i<b, bit s (fronts s z b) i=false) ∧
    ∀ i≥b, bit s (fronts s z b) i=bit s z i := by
  constructor
  · intro i hi
    apply Bool.eq_false_iff.mpr
    intro hb
    have he := ((keep s (expands s z b) i).mp hb).2
    exact Int.not_lt.mpr (paid z hi) he
  have he := caught (s:=s) (t:=b) (expands s z b) (by unfold Covers;omega)
  exact fun i hi => (coalesce he _ hi).2

/-- A single actual observer (an enlargement) realizes all comparisons,
with arbitrarily late start b and prescribed relative offset j. Its
departure word vanishes before j+P, then agrees with the baseline. -/
theorem sharp (hh : HighwayFrom s T P v) (z : Box) (A j : Nat) :
    ∃ b≥A, ∃ p, Covers p z ∧
      let w := fun i => bit s p (b+i)
      Limit s w ∧ (∀ i<j+P, w i=false) ∧ (∀ i≥j+P, w i=bit s z (b+i)) ∧
        turns w P j P=mass v := by
  obtain ⟨U,_,_,he⟩ := event_schedule hh z.a z.b z.c z.d
  let b := A+U
  let p := fronts s z (b+j+P)
  let w := fun i => bit s p (b+i)
  obtain ⟨hl,hr⟩ := mask_before s z (b+j+P)
  have h₁ : ∀ i<j+P, w i=false := fun i hi => hl _ (by omega)
  have h₂ : ∀ i≥j+P, w i=bit s z (b+i) := fun i hi => hr _ (by omega)
  refine ⟨b,by dsimp [b];omega,p,expands s z _,fun _ => ⟨b,p,fun _ _ => rfl⟩,
    h₁,h₂,?_⟩
  have hm : tally s z (b+j+P) P=mass v := by
    have hk := he (b+j+P) (by dsimp [b];omega) 1
    rw [Nat.mul_one,Nat.one_mul] at hk
    exact hk
  change turns w P j P=mass v
  rw [←hm]
  unfold turns tally marks
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have h := List.mem_range.mp hi
  rw [h₁ _ (by omega),h₂ _ (by omega),show b+(j+i+P)=b+j+P+i by omega]
  simp

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.mask_before
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.sharp
