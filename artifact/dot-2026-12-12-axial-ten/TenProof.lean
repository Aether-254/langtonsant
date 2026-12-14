import TenComplete
import TenTraversal

/-!
# Certified twenty-by-ten axial barrier
-/

namespace LangtonsAnt.AxialTen.Certified
open Generated (roster certified)

theorem aligned : AlignedBarrier := aligned_barrier certified rfl

/-- Unaligned crossing costs one extra column. Only the initial
twenty-one by ten rectangle is required to be white. -/
theorem fresh_square {X B : Int} {s : State} {n : Nat} (hw : s.pos.1<X)
    (hz : ∀ p : Point, X≤p.1 → p.1<X+21 → B≤p.2 → p.2<B+10 →
      s.board p=false)
    (he : X+21≤(run s n).pos.1) :
    ∃ i, i<n ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+21 ∧
      ((run s i).pos.2<B ∨ B+10≤(run s i).pos.2) := by
  have hn : X+roster.width+1=X+21 := by rw [show roster.width=20 by rfl];omega
  rw [←hn] at hz he ⊢
  exact fresh_barrier certified hw hz he

end LangtonsAnt.AxialTen.Certified
