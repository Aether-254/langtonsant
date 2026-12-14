import FlintMass
import TwinPhysical

/-!
# Preserving the two-cell wall overhead across large widths

The period-independent wall clocks supply 69 units across 18 cuts.
The uncovered middle has the stronger directional-charge estimate.
-/
namespace LangtonsAnt.RankPorts.TwinWall
open OddTransit DiagonalFrame

theorem Word.incidence (w : Word) : Flint.Incidence w.P w.read (w.mass false) := by
  intro k hk hw
  have h := w.cross_pair false hk (by unfold Word.span;omega)
  change w.cross false (k-1) + w.cross false k =
    OddTransit.Wall.visits w.P w.read (botLayer w.P w.read+k) at h
  rw [w.mass_step,← h,← Nat.add_assoc,← w.mass_step false (k-1),Nat.sub_add_cancel hk]

variable {P : Nat} {r : Nat → Bool}

namespace Checked

theorem interior (tab : Checked) (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) : 14*layerWidth P r + 156 ≤ 3*(P:Int) := by
  obtain ⟨w,rfl,rfl,_,_,_⟩ := choose h hd true 9 (by omega)
  have ha := lower_nine_of_check tab.bottom w.ok w.drift (by omega)
  have hc := upper_nine_of_check tab.top w.ok w.drift (by omega)
  rw [← w.mass_charge] at ha hc
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have hp := w.split_mass true (d:=9) (n:=w.span-9) (by omega)
  simp only [Bool.not_true] at hp
  have := w.span_even
  have := w.period
  have hx := Flint.splice w.ok (by rw [w.drift];rfl) (by rw [w.drift];decide) w.incidence
    (d:=9) (n:=w.span-9) (by decide) (by omega) (by omega)
    (by decide) (by omega) ha (c:=32) (by omega)
  omega

theorem flank (tab : Checked) (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    14*layerWidth P r + 156 ≤ 3*(P:Int) := by
  by_cases hw : 18 ≤ layerWidth P r
  · exact tab.interior h hd hw
  · have := tab.sharp h hd
    omega

variable {s : State} {T : Nat} {v : Point}

theorem profile (tab : Checked) (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) :
    ∃ W, Exact s T v W ∧ W%2=0 ∧ 4*W+64 ≤ (P:Int) ∧ 14*W+156 ≤ 3*(P:Int) := by
  obtain ⟨r,hc,hd,he⟩ := aligned hf h (positive h (by omega)) (by decide : 0<2) hx hy
  exact ⟨_,he,TwoCellDiagonal.layerWidth_even_of_layer_zero hc (by rw [hd];rfl),
    tab.sharp hc hd,tab.flank hc hd⟩

theorem flank_difference (tab : Checked) (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    14*(transverse v (run s i).pos - transverse v (run s j).pos)+156 ≤ 3*(P:Int) := by
  obtain ⟨_,hw,_,_,hp⟩ := tab.profile hf h hx hy
  have := hw.diff hi hj
  omega

end Checked
end LangtonsAnt.RankPorts.TwinWall
