import VaultVertical
import DuskClock

/-!
# Exact projection budget, independent of the physical period

No separate live-count, shape or charge bound is needed once the
clock fits. This statement uses the horizon stored in the word;
the packed model allows any such horizon through 148.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Word
open Vault
variable (w : Word)

theorem compressed_height (i : Nat) :
    w.window.height (Window.twinLift w.read) i ≤ w.mass w.side w.depth := by
  rw [← w.local_charge]
  exact w.wall.ant_height w.ok.1 w.drift (by decide) i

theorem project_of_fit (hd : 0<w.depth) (ht : w.window.Fits w.horizon.ticks) :
    w.Projectable := by
  refine ⟨ht,?_⟩
  intro i
  apply w.wall.ant_small w.ok.1 w.drift (by decide) hd ht w.horizon.fits
    (Window.twinGauge w.horizon w.read)
  have := w.horizon.fits
  have he : (wordPos w.read i).1%2=0 ∨ (wordPos w.read i).1%2=1 := by omega
  rcases he with h|h <;> simp [Window.twinGauge,WideHorizon.half,h] <;> omega

theorem project_iff (hd : 0<w.depth) :
    w.Projectable ↔ 2*(w.mass w.side w.depth+w.cross w.side (w.depth-1))+4 ≤ w.horizon.ticks := by
  have he : w.window.Fits w.horizon.ticks ↔
      2*(w.mass w.side w.depth+w.cross w.side (w.depth-1))+4 ≤ w.horizon.ticks := by
    rw [window,w.wall.fits_iff hd]
    change 2*(w.wall.charge w.depth+w.window.exits)+4 ≤ w.horizon.ticks ↔ _
    rw [w.local_charge,w.last_cross hd]
  exact ⟨fun h => he.mp h.1,fun h => w.project_of_fit hd (he.mpr h)⟩

end LangtonsAnt.RankPorts.TwinWall.Word
