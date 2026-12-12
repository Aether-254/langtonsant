import ObliqueExamples
import WhiteBarrier
import Structural100FreshWedge

/-!
# Fresh-window coordinates for a positive oblique normal

For the steeper slope look south, not east. Reflection in the antidiagonal
exchanges those views but reverses chirality. Complementing the board
restores the ant rule, so the reflected window starts entirely black.
No finite-support assertion is made about that complemented board.
-/
namespace LangtonsAnt.Oblique.Tilt

def mirror (p : Point) : Point := (-p.2, -p.1)

def reflect : Direction → Direction
  | .north => .west
  | .east => .south
  | .south => .east
  | .west => .north

def oppositeView (s : State) : State :=
  ⟨fun p => !(s.board (mirror p)), mirror s.pos, reflect s.dir⟩

@[simp] theorem mirror_mirror (p : Point) : mirror (mirror p) = p := by
  simp [mirror]

theorem mirror_move (p : Point) (d : Direction) :
    mirror (move p d) = move (mirror p) (reflect d) := by
  cases d <;> apply Prod.ext <;> simp [mirror,move,reflect] <;> omega

theorem mirror_turn (b : Bool) (d : Direction) : reflect (turn b d) = turn (!b) (reflect d) := by
  cases b <;> cases d <;> rfl

theorem mirror_step (s : State) : step (oppositeView s) = oppositeView (step s) := by
  simp only [step, oppositeView, mirror_mirror, mirror_move, mirror_turn, State.mk.injEq,
    and_true]
  funext p
  have he : mirror p = s.pos ↔ p = mirror s.pos := by
    constructor
    · intro h
      rw [← h, mirror_mirror]
    · intro h
      rw [h, mirror_mirror]
  simp only [LangtonsAnt.flip, he]
  split <;> rfl

def view (south : Bool) (s : State) := if south then oppositeView s else s

def advance (south : Bool) (p : Point) := if south then -p.2 else p.1

def level (south : Bool) (p : Point) := if south then -weight p else weight p

theorem view_run (o : Bool) (s : State) (n : Nat) :
    run (view o s) n = view o (run s n) := by
  cases o with
  | false => rfl
  | true =>
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [run_succ,ih,run_succ]
      exact mirror_step _

theorem view_x (o : Bool) (s : State) : (view o s).pos.1 = advance o s.pos := by
  cases o <;> rfl

theorem view_weight (o : Bool) (s : State) : weight (view o s).pos = level o s.pos := by
  cases o <;> simp [view,oppositeView,mirror,level,weight] <;> omega

theorem view_fresh {o : Bool} {s : State} {X : Int}
    (hw : ∀ p, X ≤ advance o p → s.board p = false) :
    ∀ p : Point, X ≤ p.1 → (view o s).board p = o := by
  intro p hp
  cases o with
  | false => exact hw p hp
  | true =>
    change !(s.board (mirror p)) = true
    rw [hw _ (by simp [advance,mirror]; exact hp)]
    rfl

theorem fresh (o : Bool) {s : State} (hf : FiniteSupport s.board) :
    ∃ A, advance o s.pos < A ∧ ∀ p, A ≤ advance o p → s.board p = false := by
  cases o with
  | false => exact WhiteBarrier.white_east hf
  | true =>
    obtain ⟨Y,hy,hw⟩ := FreshWedge.white_south hf
    exact ⟨-Y,by simp [advance]; omega,fun p hp => hw p (by simp [advance] at hp; omega)⟩

end LangtonsAnt.Oblique.Tilt
