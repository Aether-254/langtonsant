import WideBand
import RankedPeek

/-!
# The half-cell relabelling and outward charge estimates

Move the representative of one of the two lanes by one entire period,
and interchange lane names. The clock gap and transfer constraints are
equivariant. We therefore orient the deep scan so that its first lane
has no more visits than its second. The opposite prefix is always
checked in the same orientation.
-/

namespace LangtonsAnt.RankPorts
open Packed

namespace WideRelabel

def bias (_H : WideHorizon) (_f _b : Bool) : Int := 0

def row (H : WideHorizon) (f : Bool) (v : Row Int) : Row Int :=
  fun b => (v (b ^^ f)).map (Event.retime (· + bias H f b))

def rel (H : WideHorizon) (f : Bool) (v : Ports Int) : Ports Int :=
  fun a b => (v a (b ^^ f)).map (· + bias H f b)

theorem ports_row (H : WideHorizon) (f n : Bool) (v : Row Int) :
    ports n (row H f v) = rel H f (ports n v) := by
  funext a b
  exact port_retime n a _ _

theorem flow_rel (H : WideHorizon) (f : Bool) (v : Ports Int) (a : Bool) :
    flow (rel H f v) a = flow v a := by
  cases f <;> simp [rel, flow, Nat.add_comm]

theorem shape_rel (H : WideHorizon) (f : Bool) (v : Ports Int) :
    shape (rel H f v) =
      (if f then ⟨(shape v).j,(shape v).i,(shape v).v,(shape v).u⟩ else shape v) := by
  cases f <;> simp [rel, shape]

theorem send_rel (H : WideHorizon) (s p f : Bool) (v : Ports Int) :
    rel H f (H.send s p v) = H.send s p (rel H f v) := by
  funext a b
  have ha : previousLane p a (b ^^ f) = (previousLane p a b ^^ f) := by
    cases p <;> cases a <;> cases b <;> cases f <;> rfl
  have hb : H.lag s p a (b ^^ f) + bias H f b =
      bias H f (previousLane p a b) + H.lag s p a b := by
    cases f <;> cases s <;> cases p <;> cases a <;> cases b <;>
      simp [bias, WideHorizon.lag, WideHorizon.shift] <;> omega
  simp only [rel, WideHorizon.send, ha, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Int.add_assoc, hb]

theorem legal (H : WideHorizon) (f : Bool) {v : Row Int} {p : Bool} (h : Legal p v) :
    Legal p (row H f v) := by
  intro r
  obtain ⟨ha,hb⟩ := h (r ^^ f)
  constructor
  · rw [alternating_iff] at ha ⊢
    intro k hk
    simpa only [row, List.getElem_map, Event.retime] using
      ha k (by simpa [row] using hk)
  · unfold row Gapped
    apply List.pairwise_map.mpr
    apply hb.imp
    intro a b hab
    dsimp [Event.retime]
    omega

end WideRelabel

namespace WideWord
open WideRelabel Peek TwoCellDiagonal
variable (w : WideWord)

def view (f s : Bool) (d : Nat) := WideRelabel.row w.horizon f (w.strip s d)

def face (f s : Bool) (d : Nat) := rel w.horizon f (w.front s d)

theorem face_eq (f s : Bool) (d : Nat) :
    w.face f s d = ports true (w.view f s d) := (ports_row _ _ _ _).symm

theorem face_zero (f s : Bool) : w.face f s 0 = (fun _ _ => []) := by
  rw [face, w.front_zero]
  rfl

theorem face_step (f s : Bool) (d : Nat) (hw : 14 ≤ w.span)
    (hk : w.CutAway s) (hd : d < 13) :
    w.face f s (d+1) = w.horizon.send s (odd d) (ports false (w.view f s d)) := by
  rw [face, w.front_step s d hw hk hd, send_rel, view, ports_row]

theorem face_opposite (f s : Bool) {d n : Nat} (he : d + n = w.span) :
    ports false (w.view f s d) = w.face f (!s) n := by
  rw [view, ports_row, w.opposite_front s he]
  rfl

theorem face_valid (f s : Bool) (d : Nat) : valid (shape (w.face f s d)) := by
  change flow (w.face f s d) true = flow (w.face f s d) false
  rw [face, flow_rel, flow_rel, w.front_equal]

theorem view_legal (f s : Bool) (d : Nat) : Legal (odd d) (w.view f s d) :=
  WideRelabel.legal _ _ (w.strip_legal s d)

theorem view_flow (f s : Bool) (d : Nat) (a : Bool) :
    flow (ports false (w.view f s d)) a = w.cross s d := by
  rw [view, ports_row, flow_rel, w.far_flow]

theorem view_order (s : Bool) :
    ∃ f, (w.view f s 0 false).length ≤ (w.view f s 0 true).length := by
  rcases Nat.le_total ((w.strip s 0 false).length) ((w.strip s 0 true).length) with h|h
  · exact ⟨false, by simpa [view, WideRelabel.row] using h⟩
  · exact ⟨true, by simpa [view, WideRelabel.row] using h⟩

theorem view_small (f s : Bool) (d : Nat) :
    ∀ b, ∀ e ∈ w.view f s d b, Small e.time := by
  intro b e he
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
  simpa [Event.retime,bias] using w.strip_small s d (b ^^ f) y hy

end WideWord
end LangtonsAnt.RankPorts
