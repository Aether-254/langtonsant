import Paired136Chart
import DuskCover
import WideTwinBridge
import TwinCuts

namespace LangtonsAnt.RankPorts.SharedChart
open Packed Wide136Sight TwoCellDiagonal

theorem projection (w : TwinWall.Word) (hH : w.horizon=horizon)
    (hd : 0<w.depth) (hc : w.mass w.side w.depth≤27) : w.Projectable := by
  have hc' := w.mass_step w.side (w.depth-1)
  rw [show w.depth-1+1=w.depth by omega] at hc'
  have fit : w.window.Fits w.horizon.ticks := by
    rw [hH,TwinWall.Word.window,w.wall.fits_iff hd]
    change 2*(w.wall.charge w.depth+w.window.exits)+4≤136
    rw [w.local_charge,w.last_cross hd]
    omega
  refine ⟨fit,?_⟩
  intro i
  have hl : w.window.live.length≤54 := by
    have h : w.window.live.length+w.window.exits=2*w.wall.charge w.depth := w.wall.count hd
    rw [w.local_charge] at h
    omega
  have hr : w.window.height (Vault.Window.twinLift w.read) i≤54 := by
    have hh := Vault.squeeze_le
      (w.window.live.map (w.window.lifted (Vault.Window.twinLift w.read)))
      (w.window.lifted (Vault.Window.twinLift w.read) i)
    rw [List.length_map] at hh
    exact Nat.le_trans hh hl
  have hs := w.window.stamp_le fit i
  have hp : (wordPos w.read i).1%2=0 ∨ (wordPos w.read i).1%2=1 := by omega
  rw [hH] at hs
  change w.window.stamp i+4≤136 at hs
  unfold TwinWall.Word.balanced Vault.Window.twin Vault.Window.clock
  rw [hH]
  change -6000≤(w.window.stamp i:Int)-136*((w.window.height
      (Vault.Window.twinLift w.read) i:Int)-38)+ -(68*((wordPos w.read i).1%2)) ∧
    (w.window.stamp i:Int)-136*((w.window.height
      (Vault.Window.twinLift w.read) i:Int)-38)+ -(68*((wordPos w.read i).1%2))≤6000
  omega

theorem same_cost (w : WideWord) (u : TwinWall.Word) (hp : u.P=w.P)
    (hr : u.read=w.read) (s p : Bool) (d : Nat) :
    u.cost s d p=w.cost s d p := by
  simp only [TwinWall.Word.cost,TwinWall.Word.height,TwinWall.heightAt,TwinWall.Word.heads,
    WideWord.cost,WideWord.height,WideWord.heads,hp,hr]
  rfl

theorem same_face (w : WideWord) (u : TwinWall.Word) (hp : u.P=w.P)
    (hr : u.read=w.read) (f s : Bool) (d : Nat) :
    shape (u.face f s d)=shape (w.face f s d) := by
  rw [TwinWall.Word.face,WideWord.face,WideRelabel.shape_rel,WideRelabel.shape_rel]
  have he (a b : Bool) : (u.front s d a b).length=(w.front s d a b).length := by
    simp only [TwinWall.Word.front,TwinWall.Word.strip,TwinWall.Word.row,TwinWall.Word.layerAt,
      WideWord.front,WideWord.strip,WideWord.row,WideWord.layerAt,ports,port,List.length_map,
      List.filter_map,hp,hr]
    apply congrArg List.length
    apply List.filter_congr
    intro i _
    change ((if a then alpha u.read i == s else beta u.read i == s) == true) =
      ((if a then alpha w.read i == s else beta w.read i == s) == true)
    rw [hr]
  simp only [shape,he]

#print axioms projection
#print axioms same_cost
#print axioms same_face
end LangtonsAnt.RankPorts.SharedChart
