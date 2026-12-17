import RepriseCommon

/-!
# Exactly the full standard rotations survive vanishing padding and Hamming costs
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Wheel

variable {s : State} {v : Point} {w : Nat → Bool} {T : Nat}

theorem full_iff (h : StandardHighwayFrom s T v) (z : Box) :
    Uniform w ∧ Vanish s z w ↔ w∈Wheel.family .full := by
  have hh : PeriodicTail s := ⟨T,104,v,by decide,h.1⟩
  constructor
  · rintro ⟨hu,hv⟩
    have hm := (member_translating hh).mpr ⟨hu,hv.near⟩
    exact (common_periodic h).mp ⟨((physical_iff hh hu).mp hv).common,hm.2⟩
  intro hw
  obtain ⟨hc,q,hq,hx⟩ := (common_periodic h).mpr hw
  exact ⟨uniform_of_cycle hx hq,vanish_of_common hc z⟩

theorem standard_split (h : StandardHighwayFrom s T v) (z : Box) :
    (Uniform w ∧ Near s w ↔ w∈atlas) ∧
    (Uniform w ∧ Vanish s z w ↔ w∈Wheel.family .full) :=
  ⟨standard_iff h,full_iff h z⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.full_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.standard_split
