import RayMass
import RayCertified
import TwinCertified

/-!
# Preserving the two-cell wall overhead across large widths

The period-independent wall clocks supply 69 units across 18 cuts.
The uncovered middle has the stronger directional-charge estimate.
-/
namespace LangtonsAnt.RankPorts.TwinWall
open OddTransit DiagonalFrame

variable {P : Nat} {r : Nat → Bool}

theorem ray_interior (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) : 26*layerWidth P r + 200 ≤ 5*(P:Int) := by
  obtain ⟨w,rfl,rfl,_,_,_⟩ := choose h hd true 9 (by omega)
  have ha := lower_nine_of_check checked.bottom w.ok w.drift (by omega)
  have hc := upper_nine_of_check checked.top w.ok w.drift (by omega)
  rw [← w.mass_charge] at ha hc
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have hp := w.split_mass true (d:=9) (n:=w.span-9) (by omega)
  simp only [Bool.not_true] at hp
  have := w.span_even
  have := w.period
  have hx := Ray.splice Comet.checked w.ok (by rw [w.drift];rfl) (by rw [w.drift];decide) w.incidence
    (d:=9) (n:=w.span-9) (by decide) (by omega) (by omega)
    (by decide) (by omega) ha (c:=32) (by omega)
  omega

theorem ray_flank (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    26*layerWidth P r + 200 ≤ 5*(P:Int) := by
  by_cases hw : 18 ≤ layerWidth P r
  · exact ray_interior h hd hw
  · have := period_width h hd
    omega

variable {s : State} {T : Nat} {v : Point}

theorem ray_profile (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) :
    ∃ W, Exact s T v W ∧ W%2=0 ∧ 4*W+64 ≤ (P:Int) ∧ 26*W+200 ≤ 5*(P:Int) := by
  obtain ⟨r,hc,hd,he⟩ := aligned hf h (positive h (by omega)) (by decide : 0<2) hx hy
  exact ⟨_,he,TwoCellDiagonal.layerWidth_even_of_layer_zero hc (by rw [hd];rfl),
    period_width hc hd,ray_flank hc hd⟩

theorem ray_flank_difference (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    26*(transverse v (run s i).pos - transverse v (run s j).pos)+200 ≤ 5*(P:Int) := by
  obtain ⟨_,hw,_,_,hp⟩ := ray_profile hf h hx hy
  have := hw.diff hi hj
  omega

end LangtonsAnt.RankPorts.TwinWall
