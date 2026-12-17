import NoisyOriginal
import CostQuiet

/-!
# Sensitivity of the Hamming charge to actual marks
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

def ones : Nat → Bool := fun _ => true

theorem marks_step (w : Nat → Bool) (n : Nat) :
    marks w (n+1)=marks w n+tick (w n) := by
  unfold marks
  rw [List.range_succ,List.filter_append,List.length_append]
  cases h : w n <;> simp [h,tick]

theorem marks_ones (n : Nat) : marks ones n=n := by
  induction n with
  | zero => simp [marks]
  | succ n ih => rw [marks_step,ih];rfl

theorem mismatch_silent (w : Nat → Bool) (n : Nat) : mismatch w silent n=marks w n := by
  simp [mismatch,silent]

theorem mismatch_ones (w : Nat → Bool) (n : Nat) : mismatch ones w n+marks w n=n := by
  induction n with
  | zero => simp [mismatch,marks]
  | succ n ih =>
    unfold mismatch at *
    rw [marks_step,marks_step]
    cases w n <;> simp [ones,tick] at ih ⊢ <;> omega

theorem contrast (w u : Nat → Bool) (n : Nat) :
    marks w n≤mismatch w u n+marks u n ∧ mismatch w u n≤marks w n+marks u n := by
  induction n with
  | zero => simp [mismatch,marks]
  | succ n ih =>
    unfold mismatch at *
    rw [marks_step,marks_step,marks_step]
    cases w n <;> cases u n <;> simp [tick] <;> omega

theorem sensitivity (s : State) (p : Box) (w : Nat → Bool) (t n : Nat) :
    marks w n≤errors s p w t n+tally s p t n ∧
    errors s p w t n≤marks w n+tally s p t n :=
  contrast w _ n

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.marks_step
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.marks_ones
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.mismatch_silent
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.mismatch_ones
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.contrast
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.sensitivity
