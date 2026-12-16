import AmberFace
import AmberTilt
import ShoalClear

/-!
# All contact indices and the sharp linear cone

The last step is factored through three independent witnesses:
the exclusion at (136,16), the earlier 148 certificate and the
new joint top sweep. No particular witness is computed here.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Amber.Pending
open Shoal
variable {A B C : Int} {P : Nat} {r : Nat → Bool}
variable (hthree : ¬Hit 3) (tab : Sunset.Checked) (cyan : Cyan.Checked 34) (hv : ramp.work.good)
include hthree tab cyan hv

theorem no_hit (n : Nat) : ¬Hit n := by
  intro hh
  have := starts_five hthree cyan hh
  obtain ⟨w,h,hd,he⟩ := hh
  have := wide tab.dusk hv h hd (by omega)
  omega

theorem support (ha : 0≤A) (hb : 0≤B) (hs : A≤6*B) :
    Bound A B C ↔ C≤base A B :=
  optimal_of_none tab ha hb hs (no_hit hthree tab cyan hv)

theorem steps (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2)) :
    6*layerWidth P r+44≤(P:Int) :=
  by simpa only [Int.one_mul] using (support hthree tab cyan hv (A:=6) (B:=1) (C:=44) (by decide) (by decide)
    (by decide)).mpr (by decide) h hd

theorem physical_support (ha : 0≤A) (hb : 0≤B) (hs : A≤6*B) :
    Difference A B C ↔ C≤base A B := by
  rw [difference_iff ha,support hthree tab cyan hv ha hb hs]

theorem equality_case (ha : 0≤A) (hb : 0<B) (hs : A≤6*B)
    (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (he : A*layerWidth P r+base A B=B*(P:Int)) :
    (P=104 ∧ layerWidth P r=10) ∨ (A=6*B ∧ 6*layerWidth P r+44=(P:Int) ∧
      ((P=140 ∧ layerWidth P r=16) ∨ (164≤P ∧ 20≤layerWidth P r))) := by
  rcases (tab.frontier h hd).2 with h₀|hp
  · exact .inl h₀
  have hg := steps hthree tab cyan hv h hd
  obtain ⟨ha₁,hp₁⟩ := boundary ha hb hs (by omega) hg he
  have := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  have := minimum cyan hv h hd
  omega

end LangtonsAnt.RankPorts.TwinWall.Amber.Pending
