import CostUniform

/-!
# The zero-cost exception detects nontranslation
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

open Wheel

/-- No threshold change at all, and starts can be asked to be late. -/
def Fixed (s : State) (z : Box) (w : Nat → Bool) : Prop :=
  ∀ A n, ∃ t≥A, Reads s z t w n

variable {s : State} {w : Nat → Bool} {z : Box} {q : Nat}

theorem Fixed.affordable (h : Fixed s z w) : Affordable s z w := by
  refine ⟨0,fun n => ?_⟩
  obtain ⟨t,_,ht⟩ := h 0 n
  exact ⟨t,z,ht,Nat.le_of_eq ((gap_zero _ _).mpr rfl)⟩

theorem quiet (hs : FiniteSupport s.board) (hn : ¬PeriodicTail s) (z : Box) :
    Fixed s z silent := by
  obtain ⟨B,hB⟩ := seed_box hs
  let p : Box := ⟨-B,B,-B,B⟩
  have hp : Legit s p := hB.rectangle.ink
  obtain ⟨U,hu⟩ := eventually s z p
  intro A n
  have h : ∃ t, events s p.a p.b p.c p.d t (A+U+n+1)=[] := by
    apply Classical.byContradiction
    intro he
    apply hn
    apply (syndetic_iff (a:=p.a) (b:=p.b) (c:=p.c) (d:=p.d) hp).mp
    exact ⟨A+U+n+1,by omega,fun t => List.length_pos_iff.mpr
      (fun e => he ⟨t,e⟩)⟩
  obtain ⟨t,he⟩ := h
  refine ⟨t+(A+U),by omega,fun i hi => ?_⟩
  rw [hu _ (by omega),Nat.add_assoc]
  exact empty_iff.mp he _ (by omega)

theorem zero_iff (hs : FiniteSupport s.board) (z : Box) :
    Affordable s z silent ↔ ¬PeriodicTail s := by
  refine ⟨fun h hh => ?_,fun hn => (quiet hs hn z).affordable⟩
  obtain ⟨T,P,v,hp,ht⟩ := hh
  have hw : Member s silent := ⟨zero_limit s,1,by decide,fun _ => rfl⟩
  obtain ⟨i,hi⟩ := ((bounded_iff ht hp hw z).mp h).nonzero
  contradiction

theorem affordable_iff (hs : FiniteSupport s.board) (hc : Cycle w q)
    (hq : 0<q) (z : Box) :
    Affordable s z w ↔ Common s w ∨ (w=silent ∧ ¬PeriodicTail s) := by
  constructor
  · intro h
    by_cases ho : Nonempty w
    · exact .inl ((nonzero hs hc hq ho z).mp h)
    have he : w=silent := funext (fun i => Bool.eq_false_iff.mpr (fun hi => ho ⟨i,hi⟩))
    subst w
    exact .inr ⟨rfl,(zero_iff hs z).mp h⟩
  rintro (h|⟨rfl,h⟩)
  · exact affordable_common h z
  exact (zero_iff hs z).mpr h

theorem fixed_iff (hs : FiniteSupport s.board) (hc : Cycle w q)
    (hq : 0<q) (z : Box) : Affordable s z w ↔ Fixed s z w := by
  refine ⟨?_,Fixed.affordable⟩
  intro h
  rcases (affordable_iff hs hc hq z).mp h with g | ⟨rfl,g⟩
  · intro A n
    obtain ⟨t,ht,he⟩ := g.late hc hq z A
    exact ⟨t,ht,fun i _ => he i⟩
  exact quiet hs g z

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.Fixed.affordable
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.quiet
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.zero_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.affordable_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.fixed_iff
