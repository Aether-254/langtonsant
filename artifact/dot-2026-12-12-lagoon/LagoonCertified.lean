import LagoonSplice
import LagoonUniversal
import TwinCertified

/-!
# A two-cell clock of six units per layer plus 24

All wide words can use both certified nine-cut charges. For narrow
words the earlier sharp fourfold inequality suffices.
-/
namespace LangtonsAnt.RankPorts.TwinWall
open OddTransit DiagonalFrame
variable {P : Nat} {r : Nat → Bool}

theorem lagoon_charge (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) :
    2*(charge P r false 9 + charge P r true 9) + 6*(layerWidth P r-18) ≤ (P:Int)+8 := by
  obtain ⟨w,rfl,rfl,_,_,_⟩ := choose h hd true 9 (by omega)
  rw [← w.mass_charge,← w.mass_charge]
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have hp := w.split_mass true (d:=9) (n:=w.span-9) (by omega)
  simp only [Bool.not_true] at hp
  have := w.span_even
  have hx := Lagoon.splice w.ok w.drift w.incidence
    (d:=9) (n:=w.span-9) (by decide) (by omega) (by omega)
    (by decide) (by omega) (Nat.le_refl _) (c:=w.mass true 9) (by omega)
  omega

theorem lagoon_width (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    6*layerWidth P r + 24 ≤ (P:Int) := by
  have := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  by_cases hw : 18 ≤ layerWidth P r
  · have := lagoon_charge h hd hw
    have := lower_nine h hd (by omega)
    have := upper_nine h hd (by omega)
    have := TwoCellDiagonal.period_mod_four_eq_zero h hd
    omega
  · have := period_width h hd
    omega

theorem lagoon_physical {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) :
    ∃ W, Exact s T v W ∧ W%2=0 ∧ 6*W+24 ≤ (P:Int) := by
  obtain ⟨r,hc,hd,he⟩ := aligned hf h (positive h (by omega)) (by decide : 0<2) hx hy
  exact ⟨_,he,TwoCellDiagonal.layerWidth_even_of_layer_zero hc (by rw [hd];rfl),
    lagoon_width hc hd⟩

theorem lagoon_difference {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    6*(transverse v (run s i).pos - transverse v (run s j).pos)+24 ≤ (P:Int) := by
  obtain ⟨_,hw,_,hp⟩ := lagoon_physical hf h hx hy
  have := hw.diff hi hj
  omega

end LangtonsAnt.RankPorts.TwinWall
