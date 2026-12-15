import HaloCertificate
import HaloTrap

/-!
# Excluding short three-column or three-row displacements

Use the full kernel certificate, then rotate the displacement if needed.
No width bound and no restriction on the other coordinate are required.
-/

namespace LangtonsAnt

variable {s : State} {T P : Nat} {v : Point} {w : Nat → Bool}

theorem HighwayFrom.three_axis_lower_150 (h : HighwayFrom s T P v)
    (hf : FiniteSupport s.board) (hv : v.1.natAbs = 3 ∨ v.2.natAbs = 3) : 150 ≤ P :=
  FreshPieces.Halo.rotated_lower FreshPieces.Halo.checked h hf hv

theorem HighwayFrom.short_linf_two_150 (h : HighwayFrom s T P v)
    (hf : FiniteSupport s.board) (hP : P < 150) :
    max v.1.natAbs v.2.natAbs ≤ 2 :=
  FreshPieces.Halo.short_linf FreshPieces.Halo.checked h hf hP

theorem ConsistentWord.three_axis_lower_150 (h : ConsistentWord P w)
    (hv : (wordDrift P w).1.natAbs = 3 ∨ (wordDrift P w).2.natAbs = 3) :
    150 ≤ P := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact hh.three_axis_lower_150 hf hv

theorem ConsistentWord.short_linf_two_150 (h : ConsistentWord P w) (hP : P < 150) :
    max (wordDrift P w).1.natAbs (wordDrift P w).2.natAbs ≤ 2 := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact hh.short_linf_two_150 hf hP

#print axioms HighwayFrom.three_axis_lower_150
#print axioms HighwayFrom.short_linf_two_150
#print axioms ConsistentWord.three_axis_lower_150
#print axioms ConsistentWord.short_linf_two_150

end LangtonsAnt
