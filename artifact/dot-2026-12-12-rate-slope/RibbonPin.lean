import RibbonBracketCell

/-!
# A repaired pin inside the observed prefix

A pin tracks both the terminal stencil and all earlier offsets,
including the first 23 odd departures not used in BasePanel.
The exception at the first required mark (offset 90) is paid for
in the first 104 charge indices.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Charges

structure Fixed (s : State) (a b c d : Int) (u : Nat) : Prop where
  panel : EndPanel s a b c d u
  early : Slice s a b c d u 47

def Pin (s : State) (a b c d : Int) (t p n : Nat) : Prop :=
  ∃ r : Nat, r+452≤n ∧ (p+r)%104=0 ∧ Broad s a b c d (t+r) ∧ Fixed s a b c d (t+r)

variable {s : State} {a b c d : Int} {t p n m : Nat}

theorem Pin.back (h : Pin s a b c d (t+m) (p+m) (n-m)) (hm : m≤n) :
    Pin s a b c d t p n := by
  obtain ⟨r,hr,hp,hw,hs⟩ := h
  exact ⟨m+r,by omega,by omega,by rw [←Nat.add_assoc];exact hw,
    by rw [←Nat.add_assoc];exact hs⟩

theorem repair520 (hs : InkRectangle s a b c d) (hw : WideAt s a b c d t)
    (he : spent s a b c d t 520≤1) (h₀ : record s a b c d (t+90)=true) :
    Fixed s a b c d (t+90) := by
  have hh (i : Nat) (hi : i≤426 ∨ i=451) :
      record s a b c d (t+90+i)=true ↔ beat i := by
    by_cases ht : i=0
    · subst i;rw [Nat.add_zero,h₀];unfold beat;decide
    have hb := correct (i:=90+i) hs hw he (by omega) (by unfold inside;omega)
    rw [Nat.add_assoc,hb,beat,beat];omega
  refine ⟨⟨?_,?_,?_⟩,fun i hi => hh i (by omega)⟩
  · intro i hi
    rw [panelBase,decide_eq_true_eq] at hi
    exact hh i (by omega)
  · rw [←Bool.not_eq_true,hh 426 (by omega)];unfold beat;omega
  rw [←Bool.not_eq_true,hh 451 (by omega)];unfold beat;omega

theorem first_miss (h₀ : record s a b c d (t+90)≠true) :
    1≤spent s a b c d t 104 := by
  apply List.length_pos_of_mem (a:=90)
  rw [misses_iff]
  exact ⟨⟨88,by decide,rfl⟩,fun h => h₀ (h.mpr (by unfold beat;omega))⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Charges

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.Pin.back
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.repair520
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.first_miss
