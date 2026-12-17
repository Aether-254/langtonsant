import TracePrefix

/-!
# A periodic positive limit forces a translating tail, without padding bounds
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

variable {s : State} {p z : Box} {w : Nat → Bool} {q n T U : Nat}

theorem anchor_mark (h : bit s p T=true) : bit s (anchor s) T=true := by
  apply ((Fit.keep s (Grid.has_head s p 0) T).mp _).1
  rw [Fit.head_clamp,h]

/-- Here even the observer of **each separate mark** may vary.
Only z, used to certify the bill, needs to enclose the initial ink. -/
theorem train (hz : Legit s z) (hu : ∀ i≥U, bit s (anchor s) i=bit s z i)
    (ht : U≤T) (hq : 0<q)
    (h : ∀ k<blocks q, ∃ p, bit s p (T+q*k)=true) :
    Witnessed s (T+q*blocks q) := by
  apply blocks_trigger (a:=z.a) (b:=z.b) (c:=z.c) (d:=z.d)
    hz (Nat.two_pow_pos _) (blocks_gate hq)
  intro k hk
  obtain ⟨p,hp⟩ := h k hk
  have hb := anchor_mark hp
  rw [hu _ (by omega)] at hb
  apply List.length_pos_iff.mpr
  intro he
  have hh : bit s z (T+q*k+0)=false := empty_iff.mp he 0 hq
  rw [Nat.add_zero,hb] at hh
  contradiction

theorem Limit.physical (h : Limit s w) (hs : FiniteSupport s.board)
    (hw : Cycle w q) (hq : 0<q) (ho : Nonempty w) : PeriodicTail s := by
  obtain ⟨B,hB⟩ := seed_box hs
  let z : Box := ⟨-B,B,-B,B⟩
  have hz : Legit s z := hB.rectangle.ink
  obtain ⟨U,hU⟩ := eventually s (anchor s) z
  obtain ⟨j,hj⟩ := ho
  obtain ⟨T,p,he⟩ := h (q*U+j+q*blocks q)
  have hl := Nat.le_mul_of_pos_left U hq
  apply Witnessed.periodic (N:=T+(q*U+j)+q*blocks q)
  apply train hz hU (by omega) hq
  intro k hk
  have hm := Nat.mul_lt_mul_of_pos_left hk hq
  refine ⟨p,?_⟩
  rw [Nat.add_assoc T,he _ (by omega),hw.mul,hw.lift,hj]

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.anchor_mark
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.train
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Limit.physical
