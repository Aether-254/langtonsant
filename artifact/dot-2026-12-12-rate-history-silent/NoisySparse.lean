import NoisyContrast

/-!
# Uniform sparsity over all starts, observers and target words
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Cost

variable {s : State}

theorem tally_anchor (s : State) (p : Box) (t n : Nat) :
    tally s p t n≤tally s (anchor s) t n := by
  induction n with
  | zero => simp [tally,marks]
  | succ n ih =>
    rw [tally_step,tally_step]
    by_cases h : bit s p (t+n)=true
    · rw [anchor_mark h,h]
      exact Nat.add_le_add_right ih _
    simp only [Bool.not_eq_true] at h
    rw [h,show tick false=0 from rfl]
    omega

theorem all_sparse (hs : FiniteSupport s.board) (hn : ¬PeriodicTail s) (c : Nat) :
    ∃ N, ∀ n≥N, ∀ t p, c*tally s p t n<n := by
  obtain ⟨B,hB⟩ := seed_box hs
  let z : Box := ⟨-B,B,-B,B⟩
  have hz : Legit s z := hB.rectangle.ink
  obtain ⟨L,hL⟩ := sparse (a:=z.a) (b:=z.b) (c:=z.c) (d:=z.d) hz hn (2*c)
  refine ⟨L+2*c*gap z (anchor s)+1,fun n he t p => ?_⟩
  have e : 2*c*tally s z t n<n := hL t n (by omega)
  have g := Nat.mul_le_mul_left (2*c) (Nat.le_trans (tally_anchor s p t n)
    (relative s z (anchor s) t n))
  rw [Nat.mul_add,Nat.mul_assoc 2 c (tally s p t n)] at g
  omega

theorem all_contrast (hs : FiniteSupport s.board) (hn : ¬PeriodicTail s) (c : Nat) :
    ∃ N, ∀ n≥N, ∀ t p w,
      c*marks w n<c*errors s p w t n+n ∧
      c*errors s p w t n<c*marks w n+n := by
  obtain ⟨N,he⟩ := all_sparse hs hn c
  refine ⟨N,fun n h t p w => ?_⟩
  have g := he n h t p
  obtain ⟨hu,hv⟩ := sensitivity s p w t n
  have hu' := Nat.mul_le_mul_left c hu
  have hv' := Nat.mul_le_mul_left c hv
  rw [Nat.mul_add] at hu' hv'
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.tally_anchor
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.all_sparse
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.all_contrast
