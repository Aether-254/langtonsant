import TwinGeometry
import TwinRotate
import Period104Verified
import Dawn128Verified

/-!
# Sharp two-cell transverse overhead

The constant 64 is attained at width 10.  The wide-strip argument
gives 68 for widths at least 18. No uniqueness assertion for equality
at width 16 is inferred from the small-period inputs here.
-/
namespace LangtonsAnt.RankPorts.TwinWall

theorem aligned_width {r : Nat → Bool} (h : ConsistentWord 104 r)
    (hd : wordDrift 104 r = (2,-2)) : layerWidth 104 r = 10 := by
  obtain ⟨t,ht,he⟩ := Period104Certified.consistent_word_unique h
  exact width_of_standard h hd ht he

/-- The explicit standard seed in the frame starting seven steps later. -/
theorem attained :
    ∃ r : Nat → Bool, ConsistentWord 104 r ∧ wordDrift 104 r = (2,-2) ∧
      layerWidth 104 r = 10 := by
  let r := fun i => readColor highwaySeed.toState (7+i)
  have hw : HighwayFrom highwaySeed.toState 7 104 (-2,-2) :=
    fun n _ => highwaySeed_highway n (Nat.zero_le n)
  have hc : ConsistentWord 104 r :=
    periodic_tail_consistent_at_start highwaySeed_finite (by decide) hw
  have hd : wordDrift 104 r = (2,-2) := by
    have he : (run highwaySeed.toState 7).dir = .east := by decide +kernel
    unfold r
    rw [UnitDiagonal.wordDrift_of_highway hw,he]
    rfl
  exact ⟨r,hc,hd,aligned_width hc hd⟩

structure Checked : Prop where
  top : upperWork.good
  bottom : lowerWork.good

namespace Checked
variable {P : Nat} {r : Nat → Bool}

theorem wide (tab : Checked) (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) : 4*layerWidth P r + 68 ≤ (P : Int) :=
  wide_of_check tab.top tab.bottom h hd hw

theorem split (tab : Checked) (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    (P=104 ∧ layerWidth P r=10) ∨
    (P=128 ∧ layerWidth P r=16) ∨ 4*layerWidth P r + 68 ≤ (P : Int) := by
  by_cases hp : P < 128
  · have he := MidPeriod.consistent_period_below_128 h hp
    subst P
    exact .inl ⟨rfl,aligned_width h hd⟩
  rcases wide_or_small tab.top tab.bottom h hd with hw|hw
  · exact .inr (.inr hw)
  · have := TwoCellDiagonal.period_mod_four_eq_zero h hd
    omega

theorem sharp (tab : Checked) (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    4*layerWidth P r + 64 ≤ (P : Int) := by
  have := tab.split h hd
  omega

theorem equality (tab : Checked) (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    4*layerWidth P r + 64 = (P : Int) ↔
      P=104 ∨ (P=128 ∧ layerWidth P r=16) := by
  have := tab.split h hd
  constructor
  · omega
  · rintro (rfl|h₁)
    · have := aligned_width h hd
      omega
    · omega

theorem optimal (tab : Checked) (C : Int) :
    (∀ {P : Nat} {r : Nat → Bool}, ConsistentWord P r → wordDrift P r = (2,-2) →
      4*layerWidth P r + C ≤ (P : Int)) ↔ C ≤ 64 := by
  constructor
  · intro hu
    obtain ⟨r,h,hd,hw⟩ := attained
    have := hu h hd
    omega
  · intro hc P r h hd
    have := tab.sharp h hd
    omega

end Checked
end LangtonsAnt.RankPorts.TwinWall
