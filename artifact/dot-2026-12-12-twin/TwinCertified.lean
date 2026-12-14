import TwinCuts
import SparkTwin
import Exact128Verified

/-!
# Certified two-cell width bound and optimal additive constant

The wide-strip proof is independent of any upper bound on the period.
The only equality period is 104.  The period-128 obstruction is used only
to remove the residual narrow-width alternative, not in the wide-strip proof.
-/

namespace LangtonsAnt.RankPorts.TwinWall
open DiagonalFrame

theorem checked : Checked := ⟨upper_checked,lower_checked⟩

variable {s : State} {T P : Nat} {v : Point} {r : Nat → Bool}

theorem wide (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) : 4*layerWidth P r + 68 ≤ (P : Int) :=
  checked.wide h hd hw

theorem width_le_sixteen (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hp : P < 140) : layerWidth P r ≤ 16 := by
  have := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  have hx : 18 ≤ layerWidth P r → 4*layerWidth P r + 68 ≤ (P : Int) :=
    checked.wide h hd
  omega

theorem split (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    (P=104 ∧ layerWidth P r=10) ∨
    4*layerWidth P r + 68 ≤ (P : Int) := by
  have hu := checked.split h hd
  have he : P<132 → P=104 := MidPeriod.consistent_period_below_132 h
  omega

theorem period_width (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    4*layerWidth P r + 64 ≤ (P : Int) :=
  checked.sharp h hd

theorem equality (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    4*layerWidth P r + 64 = (P : Int) ↔ P=104 := by
  rw [checked.equality h hd]
  have he : P<132 → P=104 := MidPeriod.consistent_period_below_132 h
  omega

theorem optimal (C : Int) :
    (∀ {P : Nat} {r : Nat → Bool}, ConsistentWord P r → wordDrift P r = (2,-2) →
      4*layerWidth P r + C ≤ (P : Int)) ↔ C ≤ 64 :=
  checked.optimal C

theorem physical_width (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs = 2) (hy : v.2.natAbs = 2) :
    ∃ W, Exact s T v W ∧ W%2=0 ∧ 4*W+64 ≤ (P:Int) ∧
      (4*W+64 = (P:Int) ↔ P=104) ∧
      ((P=104 ∧ W=10 ∧ EventuallyStandard s) ∨ 4*W+68 ≤ (P:Int)) := by
  obtain ⟨W,he,hw,hc,hs⟩ := checked.exact hf h hx hy
  refine ⟨W,he,hw,hc,?_⟩
  rcases hs with ⟨hp,h₁₀,hs⟩|⟨hp,_⟩|hi
  · exact ⟨by omega,.inl ⟨hp,h₁₀,hs⟩⟩
  · have := (MidPeriod.physical_period_below_132 hf (by omega) (by omega) h).1
    omega
  · have ne : P ≠ 104 := by
      intro e
      subst P
      obtain ⟨r,h₁,h₂,h₃⟩ := aligned hf h (by decide) (by decide : 0<2) hx hy
      rw [aligned_width h₁ h₂] at h₃
      have := he.unique h₃
      omega
    exact ⟨by omega,.inr hi⟩

theorem difference (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs = 2) (hy : v.2.natAbs = 2) {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    4*(transverse v (run s i).pos - transverse v (run s j).pos)+64 ≤ (P:Int) :=
  checked.difference hf h hx hy hi hj

theorem physical_optimal (C : Int) :
    (∀ {s : State} {T P : Nat} {v : Point},
      FiniteSupport s.board → HighwayFrom s T P v → v.1.natAbs=2 → v.2.natAbs=2 →
      ∀ {i j : Nat}, T ≤ i → T ≤ j →
        4*(transverse v (run s i).pos - transverse v (run s j).pos)+C ≤ (P:Int)) ↔ C ≤ 64 :=
  checked.physical_optimal C

theorem flank (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    14*layerWidth P r + 156 ≤ 3*(P:Int) :=
  checked.flank h hd

theorem profile (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) :
    ∃ W, Exact s T v W ∧ W%2=0 ∧ 4*W+64 ≤ (P:Int) ∧ 14*W+156 ≤ 3*(P:Int) :=
  checked.profile hf h hx hy

theorem flank_difference (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    14*(transverse v (run s i).pos - transverse v (run s j).pos)+156 ≤ 3*(P:Int) :=
  checked.flank_difference hf h hx hy hi hj

theorem spark_width (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    5*layerWidth P r + 44 ≤ (P:Int) :=
  checked.spark_flank h hd

theorem spark_difference (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    5*(transverse v (run s i).pos - transverse v (run s j).pos)+44 ≤ (P:Int) :=
  checked.spark_flank_difference hf h hx hy hi hj

theorem combined (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) :
    ∃ W, Exact s T v W ∧ W%2=0 ∧ 4*W+64 ≤ (P:Int) ∧
      (4*W+64 = (P:Int) ↔ P=104) ∧ (P≠104 → 4*W+68 ≤ (P:Int)) ∧
      (P<140 → W≤16) ∧ 14*W+156 ≤ 3*(P:Int) ∧ 5*W+44 ≤ (P:Int) := by
  obtain ⟨W,he,hw,hc,eq,sp⟩ := physical_width hf h hx hy
  obtain ⟨r,hr,hd,hW⟩ := aligned hf h (positive h (by omega)) (by decide : 0<2) hx hy
  have hEq := he.unique hW
  subst W
  exact ⟨_,he,hw,hc,eq,by intro hn;rcases sp with q|q;exact (hn q.1).elim;exact q,
    width_le_sixteen hr hd,flank hr hd,spark_width hr hd⟩

end LangtonsAnt.RankPorts.TwinWall
