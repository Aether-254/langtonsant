import SunsetBalance
import SunsetScale
import DuskPay

/-!
# Global two-lane support lines and their best intercepts

The six-per-layer price is unconditional on the size of the period
once the three wall tests are supplied. The earlier period-132
obstruction is used only when the transverse width is at most 16.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Sunset.Checked
open DiagonalFrame
variable (tab : Checked)
variable {P : Nat} {r : Nat → Bool} {A B : Int}

include tab

theorem frontier (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    6*layerWidth P r+40 ≤ (P:Int) ∧
      ((P=104 ∧ layerWidth P r=10) ∨ 136≤P) := by
  by_cases hw : 20 ≤ layerWidth P r
  · obtain ⟨w,rfl,rfl,_,_,_⟩ := choose h hd true 0 (by omega)
    have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
    have ha := forty_of_check tab.dusk w.ok w.drift (by omega)
    rw [← w.mass_charge] at ha
    have := two_faces w tab.upper ha (by omega)
    omega
  have := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  by_cases hw' : 18 ≤ layerWidth P r
  · have := tab.threshold h hd hw'
    omega
  by_cases hp : P<136
  · have he := MidPeriod.consistent_period_below_136 h hp
    have := (equality h hd).mpr he
    omega
  · omega

theorem supporting (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    16*layerWidth P r+152 ≤ 3*(P:Int) ∧
    (16*layerWidth P r+152=3*(P:Int) ↔ P=104 ∨ (P=136 ∧ layerWidth P r=16)) := by
  have := tab.frontier h hd;omega

theorem five (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    5*layerWidth P r+54 ≤ (P:Int) ∧
      (5*layerWidth P r+54=(P:Int) ↔ P=104) ∧
      (P≠104 → 5*layerWidth P r+56 ≤ (P:Int)) := by
  have := tab.frontier h hd;omega

theorem affine (ha : 0≤A) (hs : 3*A≤16*B)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    A*layerWidth P r+(104*B-10*A) ≤ B*(P:Int) := by
  have := tab.frontier h hd
  exact scaled ha hs (by omega) (tab.supporting h hd).1

theorem equality_case (ha : 0≤A) (hb : 0<B) (hs : 3*A≤16*B)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    A*layerWidth P r+(104*B-10*A) = B*(P:Int) ↔
      P=104 ∨ (3*A=16*B ∧ P=136 ∧ layerWidth P r=16) := by
  have := tab.frontier h hd
  obtain ⟨hp,he⟩ := tab.supporting h hd
  constructor
  · intro hh
    have := touches ha hb hs (by omega) hp hh
    omega
  · rintro (h₀|⟨h₁,h₂,h₃⟩)
    · rw [h₀,aligned_width (h₀ ▸ h) (h₀ ▸ hd)]
      omega
    · rw [h₃,h₂]
      omega

theorem optimal (ha : 0≤A) (hs : 3*A≤16*B) (C : Int) :
    (∀ {P : Nat} {r : Nat → Bool}, ConsistentWord P r → wordDrift P r = (2,-2) →
      A*layerWidth P r+C ≤ B*(P:Int)) ↔ C ≤ 104*B-10*A := by
  constructor
  · intro hu
    obtain ⟨r,h,hd,hw⟩ := attained
    have := hu h hd
    rw [hw] at this
    omega
  · intro hc P r h hd
    have := tab.affine ha hs h hd
    omega

theorem physical {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) :
    ∃ W, Exact s T v W ∧ W%2=0 ∧ 6*W+40 ≤ (P:Int) ∧
      ((P=104 ∧ W=10 ∧ EventuallyStandard s) ∨ 136≤P) := by
  obtain ⟨r,hc,hd,he⟩ := aligned hf h (positive h (by omega)) (by decide : 0<2) hx hy
  obtain ⟨hu,hs⟩ := tab.frontier hc hd
  refine ⟨_,he,TwoCellDiagonal.layerWidth_even_of_layer_zero hc (by rw [hd];rfl),hu,?_⟩
  rcases hs with ⟨hp,hw⟩|hw
  · exact .inl ⟨hp,hw,(MidPeriod.physical_period_below_136 hf (by omega) (by omega) h).2⟩
  · exact .inr hw

theorem difference (ha : 0≤A) (hs : 3*A≤16*B)
    {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    A*(transverse v (run s i).pos - transverse v (run s j).pos)+(104*B-10*A)
      ≤ B*(P:Int) := by
  obtain ⟨r,hc,hd,he⟩ := aligned hf h (positive h (by omega)) (by decide : 0<2) hx hy
  have := tab.affine ha hs hc hd
  have := Int.mul_le_mul_of_nonneg_left (he.diff hi hj) ha
  omega

theorem physical_optimal (ha : 0≤A) (hs : 3*A≤16*B) (C : Int) :
    (∀ {s : State} {T P : Nat} {v : Point},
      FiniteSupport s.board → HighwayFrom s T P v → v.1.natAbs=2 → v.2.natAbs=2 →
      ∀ {i j : Nat}, T ≤ i → T ≤ j →
        A*(transverse v (run s i).pos - transverse v (run s j).pos)+C ≤ B*(P:Int)) ↔
      C ≤ 104*B-10*A := by
  constructor
  · intro hu
    obtain ⟨_,_,⟨i,hi,h₁⟩,⟨j,hj,h₂⟩⟩ := physical_attained
    have h := hu highwaySeed_finite highwaySeed_highway (by decide) (by decide) hj hi
    rw [show transverse (-2,-2) (run highwaySeed.toState j).pos -
        transverse (-2,-2) (run highwaySeed.toState i).pos = 10 by omega] at h
    omega
  · intro hc s T P v hf h hx hy i j hi hj
    have := tab.difference ha hs hf h hx hy hi hj
    omega

end LangtonsAnt.RankPorts.TwinWall.Sunset.Checked
