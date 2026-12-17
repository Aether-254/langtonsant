import LocalityGap

/-!
# Counting overlapping failed tests by a sliding-window ledger
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

open Noisy Cost

/-- Number of *starts* rejected at b,...,b+n−1. Each test consumes
the full 101-symbol block beginning there. -/
def failures (w : Nat → Bool) (b n : Nat) :=
  marks (fun i => !check (wordAt w (b+i))) n

def stock (f : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => stock f b k + f (b+k)

variable {s : State} {w : Nat → Bool} {v : Point} {T U P t b : Nat}

theorem stock_step (f : Nat → Nat) (b n : Nat) :
    stock f (b+1) n+f b=stock f b n+f (b+n) := by
  induction n with
  | zero => simp [stock]
  | succ n ih =>
    rw [stock,stock,show b+1+n=b+(n+1) by omega]
    omega

theorem stock_cap (f : Nat → Nat) {M n : Nat}
    (h : ∀ i<n, f (b+i)≤M) : stock f b n≤n*M := by
  induction n with
  | zero => simp [stock]
  | succ n ih =>
    rw [stock,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem failures_step (w : Nat → Bool) (b n : Nat) :
    failures w b (n+1)=failures w b n+tick (!check (wordAt w (b+n))) := by
  have hm (v : Nat → Bool) : marks v 1=tick (v 0) := by
    cases e : v 0 <;> simp [marks,List.range_succ,e,tick]
  unfold failures;rw [marks_add,hm,Nat.add_zero]

theorem collect (hh : StandardHighwayFrom s T v) (hl : Locked s (anchor s) U P)
    (ht : U≤t+b) (p : Box) (w : Nat → Bool) (n : Nat) :
    failures w b n+stock (meter s p U t w) b 101 ≤
      stock (meter s p U t w) (b+n) 101 := by
  induction n with
  | zero => simp [failures,marks]
  | succ n ih =>
    have hs := stock_step (meter s p U t w) (b+n) 101
    have hm := meter_mono s p U t w (show b+n≤b+n+101 by omega)
    rw [failures_step,←Nat.add_assoc b n 1]
    cases e : check (wordAt w (b+n))
    · have hn : meter s p U t w (b+n)≠meter s p U t w (b+n+101) := by
        intro h
        have hx := check_word.mpr (unchanged hh hl (by omega) h)
        exact Bool.false_ne_true (e.symm.trans hx)
      clear e
      rw [show tick (!false)=1 from rfl]
      omega
    clear e
    rw [show tick (!true)=0 from rfl]
    omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.stock_step
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.stock_cap
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.failures_step
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.collect
