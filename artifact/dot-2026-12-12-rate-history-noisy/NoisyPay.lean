import NoisyBlocks

/-!
# Raw padding and Hamming prices on a joint period
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

/-- Arbitrary natural weights, including zero. -/
structure Weights where
  pad : Nat
  err : Nat

def mismatch (w u : Nat → Bool) (n : Nat) := marks (fun i => w i != u i) n

def errors (s : State) (p : Box) (w : Nat → Bool) (t n : Nat) :=
  mismatch w (fun i => bit s p (t+i)) n

/-- The actual optimization objective for t,...,t+n−1. -/
def price (a : Weights) (s : State) (z p : Box) (w : Nat → Bool) (t n : Nat) :=
  a.pad*gap p z+a.err*errors s p w t n

/-- The per-block candidate objective. P and v denote a **joint**
period and its physical displacement. -/
def quote (a : Weights) (v : Point) (P : Nat) (w u : Nat → Bool) :=
  a.pad*(mass v-marks u P)+a.err*mismatch w u P

/-- The additive ledger spent within the indicated window. -/
def spent (a : Weights) (s : State) (z p : Box) (w : Nat → Bool) (t n : Nat) :=
  a.pad*(defects s p z t n).length+a.err*errors s p w t n

variable {s : State} {p z : Box} {u w : Nat → Bool} {t n P : Nat}

theorem match_errors (h : Reads s p t u n) (w : Nat → Bool) :
    errors s p w t n=mismatch w u n := by
  unfold errors mismatch marks
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  dsimp only
  rw [h i (List.mem_range.mp hi)]

theorem mismatch_mul (hw : Cycle w P) (hu : Cycle u P) (k : Nat) :
    mismatch w u (P*k)=k*mismatch w u P := by
  apply marks_mul
  intro i;dsimp only;rw [hw,hu]

theorem spent_le (a : Weights) (s : State) (z p : Box) (w : Nat → Bool) (t n : Nat) :
    spent a s z p w t n≤price a s z p w t n :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (bound s p z t n)) _

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.match_errors
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.mismatch_mul
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.spent_le
