import HistoryRemote

/-!
# Exact count and locations up to a permanent catch
-/
namespace LangtonsAnt.FinitePassage.Span.History

variable {s : State} {p q : Box} {U R n : Nat}

theorem gap_zero (p q : Box) : gap p q=0 ↔ p=q := by
  cases p;cases q
  simp only [gap,apart,Box.mk.injEq]
  omega

theorem coalesce (he : fronts s p U=fronts s q U) :
    ∀ t≥U, fronts s p t=fronts s q t ∧ bit s p t=bit s q t := by
  have h0 : distance s p q U=0 := (gap_zero _ _).mpr he
  intro t ht
  have h1 := mono s p q ht
  have h2 : distance s p q t=0 := by omega
  refine ⟨(gap_zero _ _).mp h2,?_⟩
  apply Classical.byContradiction
  intro hh
  have h3 := (drop _ _ _ _).mp hh
  omega

theorem through (he : distance s p q (R+1)=n) (hg : gap p q=n) :
    distance s p q 0=n ∧ ∀ t≤R, bit s p t=bit s q t := by
  have h0 := initial s p q
  have h1 := mono s p q (Nat.zero_le (R+1))
  refine ⟨by omega,fun t ht => ?_⟩
  apply Classical.byContradiction
  intro hh
  have h₂ := (drop _ _ _ _).mp hh
  have h₃ := mono s p q (Nat.zero_le t)
  have h₄ := mono s p q (show t+1≤R+1 by omega)
  omega

theorem complete (he : fronts s p U=fronts s q U) :
    let bad := defects s p q 0 U
    bad.Nodup ∧ bad.length=distance s p q 0 ∧
    ∀ t, t∈bad ↔ bit s p t≠bit s q t := by
  have h0 : distance s p q U=0 := (gap_zero _ _).mpr he
  have h1 := window s p q 0 U
  rw [Nat.zero_add,h0,Nat.add_zero] at h1
  refine ⟨List.nodup_range.sublist List.filter_sublist,h1,fun t => ?_⟩
  simp only [defects,List.mem_filter,List.mem_range,bne_iff_ne,Nat.zero_add]
  exact ⟨And.right,fun hd => ⟨Nat.lt_of_not_ge (fun ht => hd (coalesce he t ht).2),hd⟩⟩

end LangtonsAnt.FinitePassage.Span.History

#print axioms LangtonsAnt.FinitePassage.Span.History.gap_zero
#print axioms LangtonsAnt.FinitePassage.Span.History.coalesce
#print axioms LangtonsAnt.FinitePassage.Span.History.through
#print axioms LangtonsAnt.FinitePassage.Span.History.complete
