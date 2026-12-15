import ShoalWord

/-!
# The same optimization problem on physical translating tails

Existence of an affine obstruction does not require arbitrarily
late phases of a single trajectory. The witness at a fixed period
has both extremes in the first block of a finite-support tail.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Shoal
open DiagonalFrame

def PhysicalHit (n : Nat) :=
  ∃ s T v, FiniteSupport s.board ∧ HighwayFrom s T (100+12*n) v ∧
    v.1.natAbs=2 ∧ v.2.natAbs=2 ∧ Exact s T v (10+2*(n:Int))

def Difference (A B C : Int) :=
  ∀ {s : State} {T P : Nat} {v : Point},
    FiniteSupport s.board → HighwayFrom s T P v → v.1.natAbs=2 → v.2.natAbs=2 →
    ∀ {i j : Nat}, T ≤ i → T ≤ j →
      A*(transverse v (run s i).pos - transverse v (run s j).pos)+C ≤ B*(P:Int)

variable {A B C : Int} {n : Nat}

theorem physical_hit : PhysicalHit n ↔ Hit n :=
  exists_iff (k:=2) (by decide) _ _

theorem realize_hit (h : Hit n) :
    ∃ s, FiniteSupport s.board ∧ HighwayFrom s 0 (100+12*n) (2,-2) ∧ s.dir=.north ∧
      ∃ i j : Nat, i<100+12*n ∧ j<100+12*n ∧
        transverse (2,-2) (run s i).pos - transverse (2,-2) (run s j).pos = 10+2*(n:Int) := by
  obtain ⟨r,h,hd,hW⟩ := h
  obtain ⟨s,hf,hw,hs,_,he⟩ := realize (k:=2) (by decide) h hd
  rw [hW] at he
  refine ⟨s,hf,hw,hs,?_⟩
  obtain ⟨i,hi,j,hj,heq⟩ := he.first hw (by omega) (by decide)
  exact ⟨i,j,hi,hj,by simpa using heq⟩

theorem difference_iff (ha : 0≤A) : Difference A B C ↔ Bound A B C := by
  constructor
  · intro H P r h hd
    obtain ⟨s,hf,hw,_,_,⟨b,_,⟨i,hi,hl⟩,⟨j,hj,hu⟩⟩⟩ :=
      realize (k:=2) (by decide) h hd
    have q := H hf hw (by decide) (by decide) hj hi
    rw [hu,hl,show b+layerWidth P r-b=layerWidth P r by omega] at q
    exact q
  · intro H s T P v hf h hx hy i j hi hj
    obtain ⟨r,hc,hd,he⟩ := aligned hf h (positive h (by omega)) (by decide : 0<2) hx hy
    have := H hc hd
    have := Int.mul_le_mul_of_nonneg_left (he.diff hi hj) ha
    omega

variable (tab : Sunset.Checked)
include tab

theorem physical_reduction (ha : 0≤A) (hb : 0≤B) (hs : A≤6*B) :
    Difference A B C ↔ C≤base A B ∧ ∀ n, PhysicalHit n → C≤contact A B n := by
  rw [difference_iff ha,reduction tab ha hb hs]
  simp only [physical_hit]

theorem physical_slope {m : Nat} (hm : 0<m) :
    Difference (6*(m:Int)-2) m (44*(m:Int)+20) ↔ ∀ n, n<m → ¬PhysicalHit n := by
  rw [difference_iff (by omega),slope_test tab hm]
  simp only [physical_hit]

theorem physical_six :
    Difference 6 1 44 ↔ ∀ n, ¬PhysicalHit n := by
  rw [difference_iff (by decide),six_test tab]
  simp only [physical_hit]

end LangtonsAnt.RankPorts.TwinWall.Shoal
