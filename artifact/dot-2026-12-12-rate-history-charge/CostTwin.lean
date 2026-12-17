import CostQuiet
import FocusPair

/-!
# Counting the two marks of any projected standard target
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

open Wheel Wheel.Focus

variable {w : Nat → Bool} {a b n : Nat}

theorem marks_step (w : Nat → Bool) (n : Nat) :
    marks w (n+1)=marks w n+tick (w n) := by
  rw [marks_add]
  have h : marks (fun i => w (n+i)) 1=tick (w n) := by
    cases e : w n <;> simp [marks,tick,List.range_succ,e]
  rw [h]

theorem pair_count (h : Two w a b) (hn : n≤104) :
    marks w n=(if a<n then 1 else 0)+(if b<n then 1 else 0) := by
  induction n with
  | zero => simp [marks]
  | succ n ih =>
    rw [marks_step,ih (by omega),tick]
    have hm := h.marked n hn
    have hf := h.far
    simp only [hm]
    split <;> split <;> split <;> split <;> split <;> omega

theorem twin_count (h : Two w a b) : marks w 104=2 := by
  rw [pair_count h (Nat.le_refl _),ite_eq_left h.ha,ite_eq_left h.hb]

theorem silent_count (P : Nat) : marks silent P=0 := by
  rw [marks,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro i hi h
  contradiction

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.marks_step
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.pair_count
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.twin_count
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.silent_count
