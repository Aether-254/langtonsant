import CostTwin

/-!
# The prices of the four standard families
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

open Wheel Wheel.Focus

def fee (w : Nat → Bool) := 4-marks w 104

def familyFee : Mode → Nat
  | .full => 0
  | .even => 2
  | .odd => 2

variable {s : State} {w : Nat → Bool} {T : Nat} {v : Point} {m : Mode}

theorem standard_mass (h : StandardHighwayFrom s T v) : mass v=4 := by
  have hh := standard_components h
  rw [mass,hh.1,hh.2]

theorem full_count (h : w ∈ Wheel.family .full) : marks w 104=4 := by
  have hw : Member blank w :=
    (standard blank_standard).mpr (atlas_mem.mpr (.inr ⟨_,h⟩))
  have hg := (genuine blank_standard h).mpr rfl
  exact ((full_mass blank_standard.1 (by decide) hw).mp hg).trans
    (standard_mass blank_standard)

theorem silent_fee : fee silent=4 := by
  rw [fee,silent_count]

theorem fee_family (h : w ∈ Wheel.family m) : fee w=familyFee m := by
  cases m
  · rw [fee,full_count h];rfl
  · obtain ⟨j,hj,rfl⟩ := family_mem.mp h
    rw [fee,twin_count (even_two hj)];rfl
  obtain ⟨j,hj,rfl⟩ := family_mem.mp h
  rw [fee,twin_count (odd_two hj)];rfl

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.standard_mass
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.full_count
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.silent_fee
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.fee_family
