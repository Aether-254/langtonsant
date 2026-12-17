import LocalityRun

/-!
# Sharpness even on periodic comparison targets
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

open Wheel Wheel.Focus

/-- Alternate length-104 pieces of the two words agreeing through
position 98 inclusive. The next block supplies 99 matching symbols
after every seam. -/
def splice (i : Nat) := if i%208<104 then left i else right i

theorem splice_period : Cycle splice 208 := by
  have hl := cycle collision.1
  have hr := cycle collision.2.1
  intro i
  have h₁ : left (i+208)=left i := hl.mul i 2
  have h₂ : right (i+208)=right i := hr.mul i 2
  rw [splice,splice,Nat.add_mod_right,h₁,h₂]

private theorem twins {i : Nat} (h : i%104<99) : left i=right i := by
  rw [←(cycle collision.1).reduce i,←(cycle collision.2.1).reduce i]
  exact last_ambiguity.2 _ h

theorem splice_local : Local splice 100 := by
  intro b
  by_cases hb : b%208<104
  · refine ⟨slide left b,slide_mem collision.1 _,fun i hi => ?_⟩
    rw [slide,splice]
    split
    · rfl
    exact (twins (by omega)).symm
  refine ⟨slide right b,slide_mem collision.2.1 _,fun i hi => ?_⟩
  rw [slide,splice]
  split
  · exact twins (by omega)
  rfl

theorem splice_out : splice∉atlas := by
  intro h
  have he := cycle h 99
  rw [splice,splice,ite_eq_right (by decide),ite_eq_left (by decide),
    cycle collision.2.1 99,collision.2.2.2.1,collision.2.2.2.2] at he
  contradiction

theorem locality_threshold (n : Nat) :
    (∀ w, Cycle w 208 → Local w n → w∈atlas) ↔ 101≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro hn
    exact splice_out (h splice splice_period (fun b =>
      (splice_local b).inside (Nat.le_refl _) (by omega)))
  exact fun hn _ _ => (local_iff hn).mp

theorem local_threshold (n : Nat) :
    (∀ w, Local w n ↔ w∈atlas) ↔ 101≤n :=
  ⟨fun h => (locality_threshold n).mp (fun w _ => (h w).mp),
    fun hn _ => local_iff hn⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.splice_period
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.splice_local
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.splice_out
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.locality_threshold
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.local_threshold
