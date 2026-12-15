import TwinGeometry

/-!
# A sharper window cutoff for a fixed 132-tick projector

The global physical period is not bounded here. At this particular
horizon the centered lift still fits the signed table for as many as
82 retained phases. Four guaranteed visits per interior odd row
further reduce the exit budget of a cheap local prefix.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Word
open TwoCellDiagonal
variable (w : Word)

def Projectable : Prop :=
  w.window.Fits w.horizon.ticks ∧ ∀ i, Small (w.balanced i)

theorem projection (hH : w.horizon = WideSight.horizon) (hd : 0 < w.depth)
    (hc : w.mass w.side w.depth ≤ 41)
    (hb : 2*(w.mass w.side w.depth + w.cross w.side (w.depth-1))+4 ≤ 132) :
    w.Projectable := by
  have fit : w.window.Fits w.horizon.ticks := by
    rw [hH,window,w.wall.fits_iff hd]
    change 2*(w.wall.charge w.depth + w.window.exits) + 4 ≤ 132
    rw [local_charge,last_cross _ hd]
    exact hb
  refine ⟨fit,?_⟩
  intro i
  have hl : w.window.live.length ≤ 82 := by
    have h : w.window.live.length + w.window.exits = 2*w.wall.charge w.depth := w.wall.count hd
    rw [w.local_charge] at h
    omega
  have hr : w.window.height (Vault.Window.twinLift w.read) i ≤ 82 := by
    have hx := Vault.squeeze_le (w.window.live.map (w.window.lifted (Vault.Window.twinLift w.read)))
      (w.window.lifted (Vault.Window.twinLift w.read) i)
    rw [List.length_map] at hx
    exact Nat.le_trans hx hl
  have hs := w.window.stamp_le fit i
  have hp : (wordPos w.read i).1%2 = 0 ∨ (wordPos w.read i).1%2 = 1 := by omega
  rw [hH] at hs
  change w.window.stamp i + 4 ≤ 132 at hs
  unfold balanced Vault.Window.twin Vault.Window.clock
  rw [hH]
  change -6000 ≤ (w.window.stamp i : Int) - 132*((w.window.height
      (Vault.Window.twinLift w.read) i : Int)-38) + -(66*((wordPos w.read i).1%2)) ∧
    (w.window.stamp i : Int) - 132*((w.window.height
      (Vault.Window.twinLift w.read) i : Int)-38) + -(66*((wordPos w.read i).1%2)) ≤ 6000
  omega

theorem projectable_of_mass (hH : w.horizon = WideSight.horizon) (hd : 0 < w.depth)
    (hc : w.mass w.side w.depth ≤ 41) (hb : w.mass w.side w.depth ≤ w.depth+30) :
    w.Projectable := by
  apply w.projection hH hd hc
  have h := w.mass_gap_sharp w.side (d:=0) (n:=w.depth-1) (Nat.zero_le _)
    (by have := w.depth_le;omega)
  have hh := w.mass_step w.side (w.depth-1)
  rw [show w.depth-1+1=w.depth by omega] at hh
  omega

end LangtonsAnt.RankPorts.TwinWall.Word
