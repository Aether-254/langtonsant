import AtollCertified
import GulfCertified

/-!
# The three-lane consequence of the 17/3 ledger

The nine lower cuts cost at least 30 and the seven upper cuts cost at
least 36. The general ledger loses at most ten units in between.
Keep the two earlier inequalities for the small-width range.
-/
namespace LangtonsAnt.RankPorts.Vault
open OddTransit

variable {P : Nat} {r : Nat → Bool}

theorem atoll_interior (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hw : 16 ≤ layerWidth P r) : 17*layerWidth P r + 104 ≤ 3*(P:Int) := by
  obtain ⟨w,rfl,rfl,_,_⟩ := choose h hd true 7 (by omega)
  have ha := lower_nine w.ok w.drift (by omega)
  have hc := top_seven w.ok w.drift (by omega)
  rw [← w.mass_charge] at ha hc
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have hp := w.split_mass true (d:=7) (n:=w.span-7) (by omega)
  simp only [Bool.not_true] at hp
  have := w.span_even
  have := w.period
  have hx := OddTransit.Atoll.splice w.ok w.zero (by rw [w.drift];decide) w.incidence
    (d:=9) (n:=w.span-7) (by decide) (by omega) (by omega)
    (by decide) (by omega) ha (c:=36) (by omega)
  omega

theorem atoll_width (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3)) :
    4*layerWidth P r + 70 ≤ (P:Int) ∧ 11*layerWidth P r + 76 ≤ 2*(P:Int) ∧
      17*layerWidth P r + 104 ≤ 3*(P:Int) := by
  obtain ⟨hp,hq⟩ := gulf_width h hd
  refine ⟨hp,hq,?_⟩
  by_cases hw : 16 ≤ layerWidth P r
  · exact atoll_interior h hd hw
  · omega

variable {s : State} {T : Nat} {v : Point}

theorem atoll_physical (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=3) (hy : v.2.natAbs=3) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧
      4*W+70 ≤ (P:Int) ∧ 11*W+76 ≤ 2*(P:Int) ∧
      17*W+104 ≤ 3*(P:Int) := by
  obtain ⟨r,hc,hd,he⟩ := DiagonalFrame.aligned hf h
    (DiagonalFrame.positive h (by omega)) (by decide : 0<3) hx hy
  exact ⟨_,he,(clocks hc hd).2,atoll_width hc hd⟩

theorem atoll_difference (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=3) (hy : v.2.natAbs=3)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    17*(DiagonalFrame.transverse v (run s i).pos - DiagonalFrame.transverse v (run s j).pos)
      +104 ≤ 3*(P:Int) := by
  obtain ⟨_,hw,_,_,_,hp⟩ := atoll_physical hf h hx hy
  have := hw.diff hi hj
  omega

end LangtonsAnt.RankPorts.Vault
