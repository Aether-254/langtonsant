import DawnCertificate
import DawnTrap

/-!
# Excluding short three-column or three-row displacements

Use the full kernel certificate, then rotate the displacement if needed.
No width bound and no restriction on the other coordinate are required.
-/

namespace LangtonsAnt

variable {s : State} {T P : Nat} {v : Point} {w : Nat → Bool}

theorem HighwayFrom.three_axis_lower (h : HighwayFrom s T P v)
    (hf : FiniteSupport s.board) (hv : v.1.natAbs = 3 ∨ v.2.natAbs = 3) : 138 ≤ P :=
  FreshPieces.Dawn.rotated_lower FreshPieces.Dawn.checked h hf hv

theorem HighwayFrom.short_linf_two (h : HighwayFrom s T P v)
    (hf : FiniteSupport s.board) (hP : P < 138) :
    max v.1.natAbs v.2.natAbs ≤ 2 :=
  FreshPieces.Dawn.short_linf FreshPieces.Dawn.checked h hf hP

theorem ConsistentWord.three_axis_lower (h : ConsistentWord P w)
    (hv : (wordDrift P w).1.natAbs = 3 ∨ (wordDrift P w).2.natAbs = 3) :
    138 ≤ P := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact hh.three_axis_lower hf hv

theorem ConsistentWord.short_linf_two (h : ConsistentWord P w) (hP : P < 138) :
    max (wordDrift P w).1.natAbs (wordDrift P w).2.natAbs ≤ 2 := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact hh.short_linf_two hf hP

#print axioms HighwayFrom.three_axis_lower
#print axioms HighwayFrom.short_linf_two
#print axioms ConsistentWord.three_axis_lower
#print axioms ConsistentWord.short_linf_two

end LangtonsAnt
