import NoisySilent

/-!
# What changes with a common start at the boundary price
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

variable {s : State} {z : Box} {w : Nat → Bool} {q r : Nat} {a : Weights}

theorem outer_above (hs : FiniteSupport s.board) (hn : ¬PeriodicTail s)
    (hq : 0<q) (hw : Cycle w q) (hr : a.err*marks w q<r) (z : Box) :
    Outer s z a w q r := by
  obtain ⟨B,hB⟩ := sparse_blocks hs hn hq a
  intro t
  refine ⟨t,Nat.le_refl _,a.err*(q*B),fun k => ⟨z,?_,?_⟩⟩
  · unfold Covers;omega
  rw [price,(gap_zero z z).mpr rfl,Nat.mul_zero,Nat.zero_add]
  by_cases hk : B≤k
  · have g := hB k hk t z
    have hi := Nat.mul_le_mul_left a.err (sensitivity s z w t (q*k)).2
    rw [marks_mul hw,Nat.mul_add,Nat.mul_left_comm a.err k] at hi
    have ht := Nat.mul_le_mul_left k hr
    rw [Nat.mul_succ] at ht
    omega
  have hg : errors s z w t (q*k)≤q*B :=
    Nat.le_trans (marks_le _ _) (Nat.mul_le_mul_left q (by omega))
  exact Nat.le_trans (Nat.mul_le_mul_left a.err hg) (Nat.le_add_left _ _)

theorem more_marks (s : State) (z : Box) (t m : Nat) :
    ∃ n, m≤tally s z t n := by
  induction m with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨n,he⟩ := ih
    obtain ⟨b,hb,g⟩ := later_record s z.a z.b z.c z.d (t+n)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hb
    refine ⟨n+l+1,?_⟩
    have hu : bit s z (t+(n+l))=true := by rw [←Nat.add_assoc];exact g
    rw [tally_step,hu,tally_add,show tick true=1 from rfl]
    omega

theorem no_silent_outer (s : State) (z : Box) (ha : 0<a.pad)
    (hb : 0<a.err) (hq : 0<q) : ¬Outer s z a silent q 0 := by
  intro ho
  obtain ⟨t,_,K,hK⟩ := ho 0
  obtain ⟨n,he⟩ := more_marks s z t (K+1)
  obtain ⟨p,_,hp⟩ := hK n
  have hg := relative s p z t (q*n)
  have hu : errors s p silent t (q*n)=tally s p t (q*n) := by
    simp [errors,mismatch,silent,tally]
  rw [price,hu,Nat.mul_zero] at hp
  have h₁ := Nat.le_mul_of_pos_left (gap p z) ha
  have h₂ := Nat.le_mul_of_pos_left (tally s p t (q*n)) hb
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left n hq)
  have h₃ : tally s z t n≤tally s z t (q*n) := by
    rw [hl,tally_add];omega
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.outer_above
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.more_marks
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.no_silent_outer
