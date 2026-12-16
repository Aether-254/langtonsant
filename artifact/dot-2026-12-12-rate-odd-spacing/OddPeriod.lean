import OddExclude
import RecordShortClock

/-!
# Conditional exclusion for small untagged record periods.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {a b c d : Int} {t U q : Nat}

/-- Gaps are times of **departures** marking a new historical line.
The first and last displayed times are included; there are no controls
before or after this finite observation. -/
theorem SignalCycle.gaps (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (ho : q%2≠0) (hi : q<63) (ht : U≤t)
    (he : record s a b c d t=true) (m : Nat) :
    Pulse.View.Gaps ⟨s,a,b,c,d⟩ t q m := by
  have hh := h.train hs ho hi ht he
  constructor
  · intro i _
    apply (hh _).mpr
    exact Nat.mul_mod_right _ _
  · intro i _ j hj hf
    have hp := (hh (q*i+(1+j))).mp (by
      rw [←Nat.add_assoc,←Nat.add_assoc];exact hf)
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)] at hp
    omega

/-- Each remaining odd spacing below 63 has a separate finite test. -/
theorem SignalCycle.odd_exclusion (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (ho : q%2≠0) (hi : q<63)
    (hc : Pulse.Odd.Certified q) : False := by
  obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos (h.positive (by omega) (Nat.le_refl U))
  have he := (List.mem_filter.mp hj).2
  exact hc.exclusion (v:=⟨s,a,b,c,d⟩) (by omega) (by omega) hs
    (h.gaps hs ho hi (Nat.le_add_right U j) he _)

/-- The sole new numerical premise is the six-lag check at q=23. -/
theorem SignalCycle.minimum25_of_corner (h : SignalCycle s a b c d U q)
    (hs : InkRectangle s a b c d) (hq : 0<q)
    (hc : Pulse.Odd.Certified 23) : 25≤q := by
  have hh := h.minimum23 hs hq
  by_cases he : q%2=0
  · have := h.even_lower hs hq he;omega
  by_cases hq' : q=23
  · subst q;exact (h.odd_exclusion hs he (by decide) hc).elim
  omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.gaps
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.odd_exclusion
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.minimum25_of_corner
