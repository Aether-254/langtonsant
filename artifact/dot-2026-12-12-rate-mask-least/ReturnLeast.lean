import ReturnMask

/-!
# Full late period spectrum of a returned pair
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord

def chosen (l : List Bool) (r : Nat) := (seed (half l.length) (fee l) r).toState

variable {l : List Bool} {r k : Nat}

theorem matched (h : seek l=some (r,k)) (j : Nat) :
    let s := chosen l r
    let R := tick (half l.length) j
    (Echo s R ↔ k∣j) ∧ (Travel s R ↔ k∣j) := by
  obtain ⟨hf,hp,_⟩ := attempt_iff.mp (picked h).2.2
  exact ⟨hp.matched hf j,hp.travel hf j⟩

theorem alignment (h : seek l=some (r,k)) :
    ∃ Q, LeastReadPeriod Q (readColor (chosen l r)) ∧
      tick (half l.length) k=Nat.lcm (2*half l.length) Q := by
  obtain ⟨hf,hp,_⟩ := attempt_iff.mp (picked h).2.2
  exact hp.has_root hf

theorem least (h : seek l=some (r,k)) (hl : Primitive l) :
    LeastReadPeriod (tick (half l.length) k) (readColor (chosen l r)) := by
  obtain ⟨Q,hq,he⟩ := alignment h
  obtain ⟨_,_,_,_,_,_,_,_,_,hv⟩ := result h
  have hp : Echo (chosen l r) Q := ⟨0,fun n _ => hq.2.1 n⟩
  have hd := hl.aligned hv hp
  rw [he,Nat.lcm_eq_right hd]
  exact hq

/-- No shorter eventual translation or read period starting even arbitrarily
late. Every multiple, including the least positive one itself, works from 0. -/
theorem spectrum (h : seek l=some (r,k)) (hl : Primitive l) (R : Nat) :
    let s := chosen l r
    let P := tick (half l.length) k
    (Echo s R ↔ P∣R) ∧ (Travel s R ↔ P∣R) ∧
      ((∃ v, HighwayFrom s 0 R v) ↔ P∣R) :=
  root_spectrum (least h hl) R

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.matched
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.alignment
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.least
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.spectrum
