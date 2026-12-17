import CostSlope

/-!
# No hidden parity at bounded observer cost for positive periodic limits
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

open Wheel

variable {s : State} {z : Box} {v : Point} {w : Nat → Bool} {T P q : Nat}

/-- All prefix lengths, with no choice of physical period needed. -/
def Affordable (s : State) (z : Box) (w : Nat → Bool) : Prop :=
  ∃ K, ∀ n, ∃ t p, Reads s p t w n ∧ gap p z≤K

theorem affordable_common (h : Common s w) (z : Box) : Affordable s z w := by
  obtain ⟨p,t,e⟩ := h
  exact ⟨gap p z,fun n => ⟨t,p,fun i _ => e i,Nat.le_refl _⟩⟩

theorem Affordable.zero (h : Affordable s z w) (P : Nat) : Rate s z w P 0 := by
  obtain ⟨K,hK⟩ := h
  exact ⟨K,fun k => by simpa only [Nat.mul_zero,Nat.zero_add] using hK (P*k)⟩

theorem full_mass (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Member s w) :
    Common s w ↔ marks w P=mass v := by
  constructor
  · intro h
    have := necessary hh hp hw ((affordable_common h (anchor s)).zero P)
    have := marks_bound hh hp hw
    omega
  intro he
  obtain ⟨t,_,h⟩ := upper hh hp hw (anchor s) 0
  refine ⟨fronts s (anchor s) t,t,fun i => ?_⟩
  obtain ⟨p,_,hm,hg,_⟩ := h (i+1)
  rw [he] at hg
  have heq := (gap_zero p (fronts s (anchor s) t)).mp (by omega)
  subst p
  exact hm i (Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hp))

theorem bounded_iff (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Member s w)
    (z : Box) : Affordable s z w ↔ Common s w := by
  refine ⟨fun h => (full_mass hh hp hw).mpr ?_,fun h => affordable_common h z⟩
  have := marks_bound hh hp hw
  have := necessary hh hp hw (h.zero P)
  omega

theorem nonzero (hs : FiniteSupport s.board) (hc : Cycle w q) (hq : 0<q)
    (ho : Nonempty w) (z : Box) : Affordable s z w ↔ Common s w := by
  refine ⟨?_,fun h => affordable_common h z⟩
  intro h
  have hl : Limit s w := by
    obtain ⟨_,hm⟩ := h
    intro n
    obtain ⟨t,p,hp,_⟩ := hm n
    exact ⟨t,p,hp⟩
  obtain ⟨T,P,v,hp,hh⟩ := hl.physical hs hc hq ho
  exact (bounded_iff hh hp ⟨hl,q,hq,hc⟩ z).mp h

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.affordable_common
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.Affordable.zero
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.full_mass
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.bounded_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.nonzero
