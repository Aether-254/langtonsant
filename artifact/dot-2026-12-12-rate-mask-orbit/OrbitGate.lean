import OrbitSelect
import GateWindow

/-!
# Full-word accept or reject from a single local contact in the two-lap projection
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

open Span.Ribbon
set_option Elab.async false
attribute [local irreducible] Rapid.name hit

variable {w : List Bool} {r : Nat}

theorem word (proof : Plans) (hh : hit (Gate.project w) r=true) :
    checkConsistentWord w.length (atBit w)=true ↔
      0<w.length ∧ 104∣w.length ∧ w=Gate.turns w.length (phase r) := by
  constructor
  · intro hv
    have h := Gate.pair.mp ((Gate.raw w).symm.trans hv)
    obtain ⟨hs,he⟩ := contact proof h hh
    have hd := multiple (scan_exact.mp hs).2
    rw [Gate.size] at hd
    exact ⟨(shrink_size _).mp h.2.1.1,hd,Gate.original he⟩
  rintro ⟨hp,hd,he⟩
  exact (Gate.constructed (short r) ((congrArg shrink he).trans (Gate.repeated hp hd _))).1

def test (P : Nat) (f : Nat → Bool) :=
  let w := Gate.input P f
  match locate (Gate.project w) with
  | none => checkConsistentWord P f
  | some r => decide (0<w.length ∧ 104∣w.length) && w==Gate.turns w.length (phase r)

theorem test_eq (proof : Plans) (P : Nat) (f : Nat → Bool) :
    test P f=checkConsistentWord P f := by
  cases h : locate (Gate.project (Gate.input P f)) with
  | none => simp [test,h]
  | some r =>
    apply Bool.eq_iff_iff.mpr
    rw [←Gate.respects P f,word proof (picked h).2]
    simp only [test,h,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.word
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.test_eq
