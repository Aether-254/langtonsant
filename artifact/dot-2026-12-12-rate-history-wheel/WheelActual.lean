import WheelCount
import RecordCanonical

/-!
# Applying the catalogue to every standard highway
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

variable {s : State} {v : Point} {w : Nat → Bool} {T : Nat}

theorem actual (h : StandardHighwayFrom s T v) : Common s pulse := by
  obtain ⟨n,hn,he⟩ := standard_phase h 0 0 0 0
  refine ⟨⟨0,0,0,0⟩,T+104*n,fun i => ?_⟩
  change record s 0 0 0 0 (T+104*n+i)=pulse i
  rw [Bool.eq_iff_iff,he _ (by omega),pulse,decide_eq_true_eq,standardPulse,
    show (T+104*n+i-T)%104=i%104 by omega]

theorem standard (h : StandardHighwayFrom s T v) :
    Member s w ↔ w ∈ atlas :=
  language ⟨T,104,v,by decide,h.1⟩ (actual h) period (by decide) (by decide)

theorem genuine (h : StandardHighwayFrom s T v) {m : Mode}
    (hw : w ∈ family m) : Common s w ↔ m=.full := by
  obtain ⟨j,hj,rfl⟩ := family_mem.mp hw
  constructor
  · rintro ⟨p,t,he⟩
    have hv := standard_components h
    exact (full_only hj).mp (he.both h.1 (by omega) (by omega))
  intro he
  subst m
  exact full_common (actual h) j

theorem common_periodic (h : StandardHighwayFrom s T v) :
    (Common s w ∧ ∃ q, 0<q ∧ Cycle w q) ↔ w ∈ family .full := by
  constructor
  · rintro ⟨hg,he⟩
    have hw : Member s w := by
      obtain ⟨p,t,hh⟩ := hg
      exact ⟨hh.limit,he⟩
    rcases atlas_mem.mp ((standard h).mp hw) with h0|⟨m,hm⟩
    · obtain ⟨i,hi⟩ := hg.nonzero
      rw [h0] at hi
      contradiction
    obtain rfl := (genuine h hm).mp hg
    exact hm
  intro hw
  refine ⟨(genuine h hw).mpr rfl,104,by decide,?_⟩
  obtain ⟨j,_,rfl⟩ := family_mem.mp hw
  exact view_cycle period (by decide) _ _

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.actual
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.standard
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.genuine
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.common_periodic
