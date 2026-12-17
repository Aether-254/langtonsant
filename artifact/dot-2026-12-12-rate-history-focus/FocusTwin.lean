import FocusPair

/-!
# Uniqueness when the last four residues may be missing
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

variable {u v w : Nat → Bool} {a b d n : Nat}

theorem Two.ne (h : Two w a b) : a≠b := by
  have := h.far;omega

theorem Two.parity (h : Two w a b) {i : Nat} (hi : i<104) (he : w i=true) :
    i%2=a%2 := by
  have := (h.marked i hi).mp he
  have := h.code
  omega

theorem Twin.same_parity (h : Twin w) {i j : Nat}
    (hi : i<104) (hj : j<104) (he : w i=true) (hg : w j=true) :
    i%2=j%2 := by
  obtain ⟨a,b,h⟩ := h
  exact (h.parity hi he).trans (h.parity hj hg).symm

theorem Twin.visible (h : Twin w) : ∃ i<100, w i=true := by
  obtain ⟨a,b,g⟩ := h
  by_cases ha : a<100
  · exact ⟨a,ha,(g.marked a g.ha).mpr (.inl rfl)⟩
  have := g.ha
  have := g.hb
  have := g.far
  exact ⟨b,by omega,(g.marked b g.hb).mpr (.inr rfl)⟩

theorem Twin.partner (h : Twin w) (ha : a<100) (he : w a=true) :
    ∃ b, Two w a b := by
  obtain ⟨i,j,g⟩ := h
  rcases (g.marked a (by omega)).mp he with rfl|rfl
  · exact ⟨_,g⟩
  exact ⟨_,g.flip⟩

theorem seen_partner (h : Same u v 100) (hu : Two u a b)
    (hv : Two v a d) (hb : b<100) : b=d := by
  have he := (hu.marked b hu.hb).mpr (.inr rfl)
  rw [h b hb] at he
  exact ((hv.marked b hu.hb).mp he).resolve_left hu.ne.symm

theorem partner_unique (h : Same u v 100) (hu : Two u a b) (hv : Two v a d) :
    b=d := by
  by_cases hb : b<100
  · exact seen_partner h hu hv hb
  by_cases hd : d<100
  · exact (seen_partner h.flip hv hu hd).symm
  have hc := hu.code.trans hv.code.symm
  have := hu.hb
  have := hv.hb
  omega

theorem twin_unique (h : Same u v 100) (hu : Twin u) (hv : Twin v) :
    Same u v 104 := by
  obtain ⟨a,ha,he⟩ := hu.visible
  obtain ⟨b,hb⟩ := hu.partner ha he
  obtain ⟨d,hd⟩ := hv.partner ha ((h a ha).symm.trans he)
  obtain rfl := partner_unique h hb hd
  intro i hi
  rw [Bool.eq_iff_iff,hb.marked i hi,hd.marked i hi]

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.Two.ne
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.Two.parity
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.Twin.same_parity
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.Twin.visible
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.Twin.partner
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.seen_partner
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.partner_unique
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.twin_unique
