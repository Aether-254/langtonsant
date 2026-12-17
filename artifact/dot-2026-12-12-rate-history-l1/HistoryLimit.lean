import HistoryWindow

/-!
# Finite total Hamming distance and eventual agreement, with no orbit premise
-/
namespace LangtonsAnt.FinitePassage.Span.History

variable {s : State} {p q : Box} {T U : Nat}

private theorem minimal (s : State) (p q : Box) (n T : Nat) (h : distance s p q T≤n) :
    ∃ U≥T, ∀ t≥U, distance s p q t=distance s p q U := by
  induction n generalizing T with
  | zero =>
    refine ⟨T,Nat.le_refl _,fun t ht => ?_⟩
    have := mono s p q ht
    omega
  | succ n ih =>
    by_cases he : ∃ t≥T, distance s p q t<distance s p q T
    · obtain ⟨t,ht,hd⟩ := he
      obtain ⟨u,hu,hf⟩ := ih t (by omega)
      exact ⟨u,Nat.le_trans ht hu,hf⟩
    refine ⟨T,Nat.le_refl _,fun t ht => Nat.le_antisymm (mono s p q ht) ?_⟩
    exact Nat.le_of_not_gt (fun hlt => he ⟨t,ht,hlt⟩)

theorem settles (s : State) (p q : Box) (T : Nat) :
    ∃ U≥T, ∀ t≥U, distance s p q t=distance s p q U ∧ bit s p t=bit s q t := by
  obtain ⟨U,hU,h⟩ := minimal s p q _ T (Nat.le_refl _)
  refine ⟨U,hU,fun t ht => ⟨h t ht,?_⟩⟩
  apply Classical.byContradiction
  intro hn
  have hh := (drop s p q t).mp hn
  rw [h _ (by omega),h t ht] at hh
  exact Nat.lt_irrefl _ hh

theorem eventually (s : State) (p q : Box) :
    ∃ N, ∀ t≥N, bit s p t=bit s q t := by
  obtain ⟨N,_,hn⟩ := settles s p q 0
  exact ⟨N,fun t ht => (hn t ht).2⟩

/-- The finite *complete* list of discrepancies from T, not merely a
    prefix upper bound. The residual distance need not be zero. -/
theorem total (s : State) (p q : Box) (T : Nat) :
    ∃ (bad : List Nat) (u : Nat), bad.Nodup ∧
      (∀ i, i∈bad ↔ bit s p (T+i)≠bit s q (T+i)) ∧
      bad.length+distance s p q (T+u)=distance s p q T ∧
      bad.length≤gap p q ∧
      ∀ t≥T+u, distance s p q t=distance s p q (T+u) := by
  obtain ⟨U,hU,h⟩ := settles s p q T
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hU
  refine ⟨defects s p q T u,u,?_,?_,window _ _ _ _ _,bound _ _ _ _ _,
    fun t ht => (h t ht).1⟩
  · exact List.nodup_range.sublist List.filter_sublist
  intro i
  simp only [defects,List.mem_filter,List.mem_range,bne_iff_ne]
  refine ⟨And.right,fun hd => ⟨?_,hd⟩⟩
  exact Nat.lt_of_not_ge (fun hg => hd (h _ (Nat.add_le_add_left hg T)).2)

end LangtonsAnt.FinitePassage.Span.History

#print axioms LangtonsAnt.FinitePassage.Span.History.settles
#print axioms LangtonsAnt.FinitePassage.Span.History.eventually
#print axioms LangtonsAnt.FinitePassage.Span.History.total
