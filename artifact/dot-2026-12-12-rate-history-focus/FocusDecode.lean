import FocusWindow

/-!
# Executable promised-word decoding on exactly one hundred bits
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

/-- Relative offsets t,...,t+99 of a candidate infinite stream. -/
def panel (w : Nat → Bool) (t : Nat) :=
  (List.range 100).map (slide w t)

/-- The observed offset is known. Wrong-length inputs necessarily fail.
No search over physical orbits or observation boxes is performed. -/
def decode (t : Nat) (xs : List Bool) : Option (Nat → Bool) :=
  atlas.find? (fun w => decide (panel w t=xs))

variable {w : Nat → Bool} {t : Nat} {xs : List Bool}

theorem decode_none :
    decode t xs=none ↔ ∀ u ∈ atlas, panel u t≠xs := by
  simp only [decode,List.find?_eq_none,decide_eq_true_eq,ne_eq]

theorem wrong_length (h : xs.length≠100) : decode t xs=none := by
  apply decode_none.mpr
  rintro w _ rfl
  exact h (by simp [panel])

theorem decode_some : decode t xs=some w ↔ w ∈ atlas ∧ panel w t=xs := by
  constructor
  · intro h
    unfold decode at h
    have e := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h,of_decide_eq_true e⟩
  rintro ⟨hw,rfl⟩
  cases e : decode t (panel w t) with
  | none => exact ((decode_none.mp e) w hw rfl).elim
  | some u =>
    unfold decode at e
    have hu := List.mem_of_find?_eq_some e
    have h := List.find?_some e
    have he : panel u t=panel w t := of_decide_eq_true h
    rw [panel,panel,List.map_inj_left] at he
    have g := (window t 100).mpr (Nat.le_refl _) u hu w hw
      (fun i hi => he i (List.mem_range.mpr hi))
    exact congrArg some g

theorem decode_standard {s : State} {T : Nat} {v : Point}
    (h : StandardHighwayFrom s T v) :
    decode t xs=some w ↔ Member s w ∧ panel w t=xs := by
  rw [decode_some,standard h]

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.decode_none
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.wrong_length
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.decode_some
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.decode_standard
