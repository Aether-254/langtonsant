import SunsetSchedule
import TwinCuts

/-!
# Two consecutive charges on a 132-tick projector

There are 2C-J retained phases and J exits, not 2C retained
phases. Bounding the previous charge C-J therefore leaves room
to examine one more row even if C itself exceeds 41.
-/
namespace LangtonsAnt.RankPorts.TwinWall
open TwoCellDiagonal

namespace Word
variable (w : Word)

theorem project_pair (hH : w.horizon = WideSight.horizon) (hd : 0 < w.depth)
    (hc : w.mass w.side w.depth + w.mass w.side (w.depth-1) ≤ 82)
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
    rw [w.local_charge,w.last_cross hd] at h
    have hm := w.mass_step w.side (w.depth-1)
    rw [show w.depth-1+1=w.depth by omega] at hm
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

end Word

namespace Sunset

theorem admissible {w : Word} (hd : w.depth=10)
    (ha : w.mass true 9 ≤ 35)
    (hb : w.mass true 10 ≤ if w.mass true 9 ≤ 32 then 43 else 39) :
    upperSweep.Admissible w := by
  intro c hc he ho
  change c.even = w.cost true c.depth false at he
  change c.oddCost = w.cost true c.depth true at ho
  by_cases h₉ : c.depth<9
  · simp only [Sweep.probe,upperSweep,h₉,↓reduceIte]
    exact ⟨trivial,by omega,ha⟩
  · have hn : c.depth=9 := by omega
    rw [hn] at he ho
    have hm : c.even+c.oddCost=w.mass true 9 := by rw [he,ho,Word.mass]
    simp only [Sweep.probe,upperSweep,h₉,↓reduceIte,hm]
    exact ⟨by omega,by omega,hb⟩

variable {P : Nat} {r : Nat → Bool}

theorem fork_of_check (hv : upperSweep.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 10 ≤ layerWidth P r) (ha : charge P r true 9 ≤ 35) :
    (if charge P r true 9 ≤ 32 then 43 else 39) < charge P r true 10 := by
  obtain ⟨w,rfl,rfl,hs,he,hH⟩ := choose h hd true 10 hw
  have hm := upper_nine w.ok w.drift (by omega)
  rw [← w.mass_charge] at ha hm
  rw [← w.mass_charge,← w.mass_charge]
  by_cases hb : w.mass true 10 ≤ if w.mass true 9 ≤ 32 then 43 else 39
  · refine False.elim (Sweep.excluded hv hH hs.symm he.symm ?_ (by decide)
      (admissible he ha hb))
    have hc : w.mass true 10 ≤ 43 := by split at hb <;> omega
    have hh := w.mass_step true 9
    rw [show 9+1=10 by decide] at hh
    apply w.project_pair hH (by omega)
    · rw [hs,he,show 10-1=9 by decide]
      omega
    · rw [hs,he,show 10-1=9 by decide]
      omega
  · omega

theorem upper_of_check (hv : upperSweep.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 10 ≤ layerWidth P r) (ha : charge P r true 9 ≤ 35) :
    40 ≤ charge P r true 10 := by
  have := fork_of_check hv h hd hw ha
  split at this <;> omega

theorem edge_of_check (hv : upperSweep.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 10 ≤ layerWidth P r) (ha : charge P r true 9 ≤ 32) :
    44 ≤ charge P r true 10 := by
  have := fork_of_check hv h hd hw (by omega)
  rw [ite_eq_left ha] at this
  omega

theorem lower_of_check (hv : lowerProbe.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 8 ≤ layerWidth P r) : 31 ≤ charge P r false 8 :=
  projected_charge (q:=lowerProbe) hv h hd hw (by decide) (by decide) (by decide)

end Sunset
end LangtonsAnt.RankPorts.TwinWall
