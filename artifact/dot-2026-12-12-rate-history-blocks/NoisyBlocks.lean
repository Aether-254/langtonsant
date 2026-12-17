import NoisyFrozen

/-!
# Only two disjoint blocks can contain first late marks
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel

/-- Indices, not departure offsets. Each index i denotes the half-open
departure interval [t+n*i,t+n*i+n). -/
def jumps (s : State) (p : Box) (U t n k : Nat) :=
  (List.range k).filter fun i =>
    rank s p U (t+n*i) != rank s p U (t+n*i+n)

theorem jump_bill (s : State) (p : Box) (U t n k : Nat) :
    rank s p U t+(jumps s p U t n k).length≤rank s p U (t+n*k) := by
  induction k with
  | zero => simp [jumps]
  | succ k ih =>
    have hg := rank_mono s p U (Nat.le_add_right (t+n*k) n)
    unfold jumps at ih ⊢
    rw [Nat.mul_succ,←Nat.add_assoc,List.range_succ,List.filter_append,List.length_append]
    by_cases he : rank s p U (t+n*k)=rank s p U (t+n*k+n)
    · simp [he]
      omega
    simp [he]
    omega

theorem two_blocks {s : State} (hh : PeriodicTail s) :
    ∃ U, ∀ t≥U, ∀ p n k,
      let bad := jumps s p U t n k
      bad.Nodup ∧ bad.length≤2 ∧
      ∀ i<k, i ∉ bad → ∃ u, Member s u ∧ Reads s p (t+n*i) u n := by
  obtain ⟨U,P,h⟩ := lock hh (anchor s)
  refine ⟨U,fun t ht p n k => ?_⟩
  have hg := jump_bill s p U t n k
  have hm := rank_bound s p U (t+n*k)
  refine ⟨List.nodup_range.sublist List.filter_sublist,by omega,?_⟩
  intro i hi hn
  apply stable h (by omega)
  apply Classical.byContradiction
  exact fun e => hn (List.mem_filter.mpr ⟨List.mem_range.mpr hi,bne_iff_ne.mpr e⟩)

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.jump_bill
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.two_blocks
