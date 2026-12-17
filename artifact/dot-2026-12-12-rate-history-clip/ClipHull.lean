import TraceTail

/-!
# Legalizing arbitrary observers by intersection of their record streams
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

open Fit Grid

variable {s : State} {p q z : Box} {t : Nat}

theorem hull_left (p z : Box) : Covers (hull p z) p :=
  (covers_hull.mp (covers_self _)).1

theorem hull_right (p z : Box) : Covers (hull p z) z :=
  (covers_hull.mp (covers_self _)).2

theorem legal (hz : Legit s z) (p : Box) : Legit s (hull p z) :=
  (hull_right _ _).legit hz

theorem intersection (s : State) (p z : Box) (t : Nat) :
    bit s (hull p z) t=(bit s p t && bit s z t) := by
  rw [Bool.eq_iff_iff,Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨((keep s (hull_left p z) t).mp h).1,
      ((keep s (hull_right p z) t).mp h).1⟩
  rintro ⟨hp,hz⟩
  apply (keep s (hull_left p z) t).mpr
  refine ⟨hp,?_⟩
  have hx := Int.lt_of_le_of_lt
    (covers_iff.mp (expands s p t) _) ((mark s p t).mp hp)
  have hy := Int.lt_of_le_of_lt
    (covers_iff.mp (expands s z t) _) ((mark s z t).mp hz)
  rw [wall_hull]
  omega

theorem removed (s : State) (p z : Box) (t : Nat) :
    bit s p t≠bit s (hull p z) t ↔ bit s p t=true ∧ bit s z t=false := by
  rw [intersection]
  cases bit s p t <;> cases bit s z t <;> decide

theorem uniform (s : State) (z : Box) :
    ∃ H, ∀ p t, H≤t → bit s (hull p z) t=bit s p t := by
  obtain ⟨H,he⟩ := eventually s (anchor s) z
  refine ⟨H,fun p t ht => ?_⟩
  rw [intersection]
  cases hb : bit s p t
  · rfl
  rw [←he _ ht,anchor_mark hb]
  rfl

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.hull_left
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.hull_right
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.legal
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.intersection
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.removed
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.uniform
