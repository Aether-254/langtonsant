import ClipMinimum

/-!
# Exact changes in arbitrary Hamming comparisons under clipping
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

/-- Hamming comparisons with a fixed relative target. -/
def count (s : State) (p : Box) (w : Nat → Bool) (t n : Nat) :=
  ((List.range n).filter (fun i => bit s p (t+i) != w i)).length

/-- Removed observations whose target values equal a. Those at true
become errors, while those at false cease to be errors. -/
def loss (a : Bool) (s : State) (z p : Box) (w : Nat → Bool) (t n : Nat) :=
  ((defects s p (hull p z) t n).filter (fun i => w i==a)).length

theorem exchange (s : State) (z p : Box) (w : Nat → Bool) (t n : Nat) :
    count s (hull p z) w t n+loss false s z p w t n=
      count s p w t n+loss true s z p w t n := by
  induction n with
  | zero => simp [count,loss,defects]
  | succ n ih =>
    unfold count loss defects at *
    simp only [List.range_succ,List.filter_append,List.length_append]
    simp only [intersection] at ih ⊢
    cases hp : bit s p (t+n) <;> cases hz : bit s z (t+n) <;> cases hw : w n <;>
      simp [hp,hz,hw] at ih ⊢ <;> omega

theorem loss_le (a : Bool) (s : State) (z p : Box) (w : Nat → Bool) (t n : Nat) :
    loss a s z p w t n≤debt s z p t n := List.length_filter_le _ _

theorem excess (s : State) (z p : Box) (w : Nat → Bool) (t n : Nat) :
    count s (hull p z) w t n≤count s p w t n+loss true s z p w t n := by
  have := exchange s z p w t n
  omega

theorem total (s : State) (z p : Box) (w : Nat → Bool) (t n : Nat) :
    count s (hull p z) w t n≤count s p w t n+gap (anchor s) z := by
  have := excess s z p w t n
  have := loss_le true s z p w t n
  have := bound s z p t n
  omega

theorem late (s : State) (z : Box) :
    ∃ H, ∀ p t, H≤t → (∀ i, bit s (hull p z) (t+i)=bit s p (t+i)) ∧
      ∀ w n, count s (hull p z) w t n=count s p w t n := by
  obtain ⟨H,he⟩ := uniform s z
  refine ⟨H,fun p t ht => ?_⟩
  have hg (i : Nat) := he p (t+i) (by omega)
  exact ⟨hg,fun w n => by simp only [count,hg]⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.exchange
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.loss_le
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.excess
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.total
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.late
