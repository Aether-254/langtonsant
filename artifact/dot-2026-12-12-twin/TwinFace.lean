import TwinMass
import WideRelabel

/-! # Lane relabelling and terminal counts for balanced wall projections -/
namespace LangtonsAnt.RankPorts.TwinWall.Word
open WideRelabel Peek TwoCellDiagonal
variable (w : Word)

def view (f s : Bool) (d : Nat) := WideRelabel.row w.horizon f (w.strip s d)

def face (f s : Bool) (d : Nat) := rel w.horizon f (w.front s d)

theorem face_eq (f s : Bool) (d : Nat) :
    w.face f s d = ports true (w.view f s d) := (ports_row _ _ _ _).symm

theorem face_zero (f s : Bool) : w.face f s 0 = (fun _ _ => []) := by
  rw [face, w.front_zero]
  rfl

theorem face_step (f s : Bool) (d : Nat) (hs : s = w.side) (hd : d+1 < w.depth) :
    w.face f s (d+1) = w.horizon.send s (odd d) (ports false (w.view f s d)) := by
  rw [face, w.front_step hs hd, send_rel, view, ports_row]

theorem face_opposite (f s : Bool) {d n : Nat} (he : d + n = w.span) :
    ports false (w.view f s d) = w.face f (!s) n := by
  rw [view, ports_row, w.opposite_front s he]
  rfl

theorem face_valid (f s : Bool) (d : Nat) : valid (shape (w.face f s d)) := by
  change flow (w.face f s d) true = flow (w.face f s d) false
  rw [face, flow_rel, flow_rel, w.front_equal]

theorem view_legal (ht : w.Trimmed) (f s : Bool) (d : Nat) (hs : s = w.side) (hd : d < w.depth) : Legal (odd d) (w.view f s d) :=
  WideRelabel.legal _ _ (w.strip_legal ht hs hd)

theorem view_flow (f s : Bool) (d : Nat) (a : Bool) :
    flow (ports false (w.view f s d)) a = w.cross s d := by
  rw [view, ports_row, flow_rel, w.far_flow]

theorem view_order (s : Bool) :
    ∃ f, (w.view f s 0 false).length ≤ (w.view f s 0 true).length := by
  rcases Nat.le_total ((w.strip s 0 false).length) ((w.strip s 0 true).length) with h|h
  · exact ⟨false, by simpa [view, WideRelabel.row] using h⟩
  · exact ⟨true, by simpa [view, WideRelabel.row] using h⟩

theorem view_small (ht : w.Trimmed) (f s : Bool) (d : Nat) :
    ∀ b, ∀ e ∈ w.view f s d b, Small e.time := by
  intro b e he
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
  simpa [Event.retime,bias] using w.strip_small ht s d (b ^^ f) y hy

theorem front_shape (s : Bool) (d : Nat) :
    shape (w.front s (d+1)) = shape (w.horizon.send s (odd d) (ports false (w.strip s d))) := by
  have he (a b : Bool) :
      (w.front s (d+1) a b).length = (w.horizon.send s (odd d) (ports false (w.strip s d)) a b).length := by
    change (w.pins s (w.layerAt s (d+1)) a b).length = _
    rw [layerAt_next,w.counts,w.layerAt_parity]
    simp [WideHorizon.send,strip]
  simp only [shape,he]

theorem face_shape (f s : Bool) (d : Nat) :
    shape (w.face f s (d+1)) =
      shape (w.horizon.send s (odd d) (ports false (w.view f s d))) := by
  rw [face,view,ports_row,←send_rel,shape_rel,shape_rel,w.front_shape]

end LangtonsAnt.RankPorts.TwinWall.Word
