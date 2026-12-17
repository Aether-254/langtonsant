import OrbitOnset

/-!
# The classification target is unavoidability of one fixed signed contact
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

open Span.Ribbon
set_option Elab.async false

def Unavoidable : Prop :=
  ∀ l, Occurs l → (locate l).isSome=true

def Geometric : Prop :=
  ∀ w : List Bool, checkConsistentWord w.length (atBit w)=true →
    (locate (Gate.project w)).isSome=true

theorem reduction (proof : Plans) : ConsistentWordsAreStandard ↔ Unavoidable := by
  rw [←periodicIsStandard_iff_consistentWordsAreStandard]
  constructor
  · intro h l ho
    apply detected
    apply Classical.byContradiction
    intro hn
    exact Bool.false_ne_true ((forbidden h l).symm.trans (bad_iff.mpr ⟨ho,hn⟩))
  intro h s hs ht
  obtain ⟨v,rfl,hv⟩ := Gauge.enclosed hs
  obtain ⟨U,q,hq,hc⟩ := (Span.repeats_iff hv).mpr ht
  obtain ⟨l,hl,ha⟩ := Gauge.observe (v:=v) hc hq
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp (h l ⟨hl,v,U,hv,ha⟩)
  obtain ⟨u,hd,_,hf⟩ := applied proof hv hl ha (picked hr).2
  exact ⟨_,u,hd,hf⟩

theorem all_inputs : Unavoidable ↔ Geometric := by
  constructor
  · intro h w hw
    obtain ⟨hl,_,v,T,hv,ha,_⟩ := Gate.pair.mp ((Gate.raw w).symm.trans hw)
    exact h _ ⟨hl,v,T,hv,ha⟩
  intro h l ho
  obtain ⟨w,hw⟩ := has_name ho
  have hc : checkConsistentWord w.length (atBit w)=true :=
    (Gate.raw w).trans (Audit.inputs.mp (Gauge.realizable hw)).2
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp (h w hc)
  have hh : hit l r=true := by
    have h₁ := (picked hr).2
    unfold hit at *
    rw [Gate.same_profile,Gauge.exact_profile hw] at h₁
    exact h₁
  rw [locate,List.find?_isSome]
  refine ⟨r%l.length,List.mem_range.mpr (Nat.mod_lt _ ho.1),?_⟩
  have he : (fun i => atBit l (r%l.length+i))=(fun i => atBit l (r+i)) := by
    funext i;rw [atBit,atBit,Nat.mod_add_mod]
  unfold hit at hh ⊢
  rw [he];exact hh

theorem geometric (proof : Plans) : ConsistentWordsAreStandard ↔ Geometric :=
  (reduction proof).trans all_inputs

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.reduction
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.all_inputs
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.geometric
