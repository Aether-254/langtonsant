import RayMass
import RayCertified
import FlintCrest

/-!
# Keeping the three-cell wall overhead across large widths

The nine lower cuts cost at least 30 and the seven upper cuts cost at
least 36. Between them the odd rows satisfy the directional charge
bound, with at most twelve unpaid units across both ends of the intervening gap.
-/
namespace LangtonsAnt.RankPorts.Vault
open OddTransit

variable {P : Nat} {r : Nat → Bool}

theorem ray_interior (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hw : 16 ≤ layerWidth P r) : 26*layerWidth P r + 222 ≤ 5*(P:Int) := by
  obtain ⟨w,rfl,rfl,_,_⟩ := choose h hd true 7 (by omega)
  have ha := lower_nine w.ok w.drift (by omega)
  have hc := top_seven w.ok w.drift (by omega)
  rw [← w.mass_charge] at ha hc
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have hp := w.split_mass true (d:=7) (n:=w.span-7) (by omega)
  simp only [Bool.not_true] at hp
  have := w.span_even
  have := w.period
  have hx := Ray.splice Comet.checked w.ok w.zero (by rw [w.drift];decide) w.incidence
    (d:=9) (n:=w.span-7) (by decide) (by omega) (by omega)
    (by decide) (by omega) ha (c:=36) (by omega)
  omega

theorem ray_width (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3)) :
    4*layerWidth P r + 70 ≤ (P:Int) ∧ 26*layerWidth P r + 222 ≤ 5*(P:Int) := by
  have hp := period_width h hd
  refine ⟨hp,?_⟩
  by_cases hw : 16 ≤ layerWidth P r
  · exact ray_interior h hd hw
  · omega

variable {s : State} {T : Nat} {v : Point}

theorem ray_physical (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=3) (hy : v.2.natAbs=3) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧
      4*W+70 ≤ (P:Int) ∧ 26*W+222 ≤ 5*(P:Int) := by
  obtain ⟨r,hc,hd,he⟩ := DiagonalFrame.aligned hf h
    (DiagonalFrame.positive h (by omega)) (by decide : 0<3) hx hy
  exact ⟨_,he,(clocks hc hd).2,ray_width hc hd⟩

theorem ray_difference (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=3) (hy : v.2.natAbs=3)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    26*(DiagonalFrame.transverse v (run s i).pos - DiagonalFrame.transverse v (run s j).pos)
      +222 ≤ 5*(P:Int) := by
  obtain ⟨_,hw,_,_,hp⟩ := ray_physical hf h hx hy
  have := hw.diff hi hj
  omega

end LangtonsAnt.RankPorts.Vault
