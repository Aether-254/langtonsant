import NoisySparse

/-!
# The exact silent benchmark with independently varying starts
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

variable {s : State} {z : Box} {w : Nat → Bool} {q r : Nat} {a : Weights}

theorem sparse_blocks (hs : FiniteSupport s.board) (hn : ¬PeriodicTail s)
    (hq : 0<q) (a : Weights) :
    ∃ K, ∀ k≥K, ∀ t p, 2*(a.err*tally s p t (q*k))<k := by
  obtain ⟨K,he⟩ := all_sparse hs hn (q*(2*a.err))
  refine ⟨K,fun k hk t p => ?_⟩
  have h := he (q*k) (Nat.le_trans hk (Nat.le_mul_of_pos_left k hq)) t p
  rw [Nat.mul_assoc q,Nat.mul_assoc 2] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem silent_lower (hs : FiniteSupport s.board) (hn : ¬PeriodicTail s)
    (hq : 0<q) (hw : Cycle w q) (h : Budget s z a w q r) :
    a.err*marks w q≤r := by
  obtain ⟨K,he⟩ := h
  obtain ⟨B,hB⟩ := sparse_blocks hs hn hq a
  let k := B+2*K+1
  have hk : k=B+2*K+1 := rfl
  obtain ⟨t,p,hp⟩ := he k
  have g := hB k (by omega) t p
  have hi := Nat.mul_le_mul_left a.err (sensitivity s p w t (q*k)).1
  rw [marks_mul hw,Nat.mul_left_comm a.err k,Nat.mul_add] at hi
  unfold price at hp
  apply Nat.le_of_not_gt
  intro he
  have ht := Nat.mul_le_mul_left k (show r+1≤a.err*marks w q by omega)
  rw [Nat.mul_add,Nat.mul_one] at ht
  omega

theorem quiet_price (hs : FiniteSupport s.board) (hn : ¬PeriodicTail s)
    (hw : Cycle w q) (z : Box) (a : Weights) (k A : Nat) :
    ∃ t≥A, Reads s z t silent (q*k) ∧
      price a s z z w t (q*k)=k*(a.err*marks w q) := by
  obtain ⟨t,ht,h⟩ := quiet hs hn z A (q*k)
  refine ⟨t,ht,h,?_⟩
  rw [price,(gap_zero z z).mpr rfl,Nat.mul_zero,Nat.zero_add,
    match_errors h w,mismatch_silent,marks_mul hw,Nat.mul_left_comm]

theorem silent_rate (hs : FiniteSupport s.board) (hn : ¬PeriodicTail s)
    (hq : 0<q) (hw : Cycle w q) (z : Box) (a : Weights) (r : Nat) :
    Budget s z a w q r ↔ a.err*marks w q≤r := by
  refine ⟨silent_lower hs hn hq hw,fun he => ⟨0,fun k => ?_⟩⟩
  obtain ⟨t,_,_,hg⟩ := quiet_price hs hn hw z a k 0
  exact ⟨t,z,Nat.le_trans (Nat.le_of_eq hg) (Nat.mul_le_mul_left k he)⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.sparse_blocks
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.silent_lower
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.quiet_price
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.silent_rate
