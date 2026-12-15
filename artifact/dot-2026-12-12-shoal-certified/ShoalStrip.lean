import ShoalPhysical

/-!
# Isolating the 136-by-16 obstruction

With only the core wall prices, the first possible hit is n = 3.
For a rational slope at most 11/2 no other index can spoil the
standard intercept. The cutoff can be raised if later hits are
separately excluded.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Shoal
variable {A B C : Int}

theorem hit_three : Hit 3 ↔
    ∃ r, ConsistentWord 136 r ∧ wordDrift 136 r=(2,-2) ∧ layerWidth 136 r=16 := by
  simp [Hit]

theorem physical_three : PhysicalHit 3 ↔
    ∃ s T v, FiniteSupport s.board ∧ HighwayFrom s T 136 v ∧
      v.1.natAbs=2 ∧ v.2.natAbs=2 ∧ DiagonalFrame.Exact s T v 16 := by
  simp [PhysicalHit]

theorem third_price : contact A B 3 = 136*B-16*A := by
  unfold contact
  omega

variable (tab : Sunset.Checked)
include tab

theorem cutoff {N : Nat} (ha : 0≤A) (hb : 0≤B) (hs : A≤6*B)
    (hc : 2*B≤(6*B-A)*(N:Int)) (hr : ∀ n, 4≤n → n<N → ¬Hit n) :
    Bound A B C ↔ C≤base A B ∧ (Hit 3 → C≤136*B-16*A) := by
  rw [reduction tab ha hb hs,← third_price]
  constructor
  · exact fun ⟨h,g⟩ => ⟨h,g 3⟩
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    intro n hn
    by_cases he : n=3
    · subst n; exact g hn
    · have := hn.lower
      have hl : N≤n := Nat.le_of_not_gt fun hh => hr n (by omega) hh hn
      exact Int.le_trans h (Int.le_trans (base_contact.mpr hc) (contact_mono hs hl))

theorem half (ha : 0≤A) (hs : 2*A≤11*B) :
    Bound A B C ↔ C≤base A B ∧ (Hit 3 → C≤136*B-16*A) :=
  cutoff tab (N:=4) ha (by omega) (by omega) (by omega) (by omega)

theorem half_support (hi : 16*B<3*A) (hs : 2*A≤11*B) :
    Bound A B (base A B) ↔ ¬Hit 3 := by
  rw [half tab (by omega) hs]
  unfold base
  constructor
  · intro h he
    have := h.2 he
    omega
  · exact fun h => ⟨Int.le_refl _,fun he => (h he).elim⟩

theorem physical_half (ha : 0≤A) (hs : 2*A≤11*B) :
    Difference A B C ↔ C≤base A B ∧ (PhysicalHit 3 → C≤136*B-16*A) := by
  rw [difference_iff ha,half tab ha hs,physical_hit]

theorem endpoint_iff : Bound 11 2 98 ↔ ¬Hit 3 :=
  half_support tab (by decide) (by decide)

theorem physical_endpoint_iff : Difference 11 2 98 ↔ ¬PhysicalHit 3 := by
  rw [difference_iff (by decide),endpoint_iff tab,physical_hit]

end LangtonsAnt.RankPorts.TwinWall.Shoal
