import TenClassification
import TenWay

namespace LangtonsAnt.WidthTen

/-- The alternative east-entry phase of the canonical southeast highway.
Only the east half-strip is inspected before the canonical seed. -/
theorem shifted_ten_seed {X B : Int} {s : State}
    (hx : s.pos.1 = X) (hy : weight s.pos = B+4) (hd : s.dir = .east)
    (hz : CellMask X B s.board 113405996226332597568814) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  have h : go 27 113405996226332597568814 0 (weight s.pos-B) s.dir = .seed := by
    rw [show weight s.pos-B=4 by omega,hd]
    decide +kernel
  obtain ⟨j,hj,hw,hdir,hm⟩ := go_seed_witness hx hz h
  obtain ⟨T,hs⟩ := canonical_seed (s := run s j) rfl hw hdir hm
  exact ⟨j+T,standard_of_suffix hs⟩

#print axioms shifted_ten_seed

end LangtonsAnt.WidthTen
