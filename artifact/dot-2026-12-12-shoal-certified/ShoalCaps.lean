import ShoalStrip
import CyanProof

/-! # The width-eighteen clearance lifts the cutoff to 28/5 -/
namespace LangtonsAnt.RankPorts.TwinWall.Shoal
variable {A B C : Int} (tab : Sunset.Checked) (cyan : Cyan.Checked 34)
include cyan

theorem fourth_clear : ¬Hit 4 := by
  rintro ⟨r,h,hd,hw⟩
  have := cyan.narrow (by decide) h hd (by decide)
  omega

include tab

theorem fifth (ha : 0≤A) (hs : 5*A≤28*B) :
    Bound A B C ↔ C≤base A B ∧ (Hit 3 → C≤136*B-16*A) := by
  apply cutoff tab (N:=5) ha (by omega) (by omega) (by omega)
  intro n hn hp
  rw [show n=4 by omega]
  exact fourth_clear cyan

theorem fifth_support (hi : 16*B<3*A) (hs : 5*A≤28*B) :
    Bound A B (base A B) ↔ ¬Hit 3 := by
  rw [fifth tab cyan (by omega) hs]
  unfold base
  constructor
  · intro h he
    have := h.2 he
    omega
  · exact fun h => ⟨Int.le_refl _,fun he => (h he).elim⟩

theorem physical_fifth (ha : 0≤A) (hs : 5*A≤28*B) :
    Difference A B C ↔ C≤base A B ∧ (PhysicalHit 3 → C≤136*B-16*A) := by
  rw [difference_iff ha,fifth tab cyan ha hs,physical_hit]

theorem twenty_eight : Bound 28 5 240 ↔ ¬Hit 3 :=
  fifth_support tab cyan (by decide) (by decide)

theorem physical_twenty_eight : Difference 28 5 240 ↔ ¬PhysicalHit 3 := by
  rw [difference_iff (by decide),twenty_eight tab cyan,physical_hit]

end LangtonsAnt.RankPorts.TwinWall.Shoal
