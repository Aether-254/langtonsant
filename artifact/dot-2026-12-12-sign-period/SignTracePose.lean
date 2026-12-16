import LangtonsAnt

/-!
# Query differences from an arbitrary fixed reference board

An observed bit is the disagreement, just before the flip,
between the current color and the reference at that query.
A reference and an absolute pose suffice to interpret it as a
turn and update the pose, without knowing either entire ant board.
-/

namespace LangtonsAnt.SignTrace

abbrev Pose := Point × Direction

def view (s : State) (i : Nat) : Pose := ((run s i).pos,(run s i).dir)

def signal (R : Board) (s : State) (i : Nat) :=
  readColor s i ^^ R (run s i).pos

def interpret (R : Board) (v : Pose) (b : Bool) := b ^^ R v.1

def advance (R : Board) (v : Pose) (b : Bool) : Pose :=
  let d := turn (interpret R v b) v.2
  (move v.1 d,d)

def sign : Direction → Bool
  | .north | .east => false
  | .south | .west => true

def plain : Board := fun _ => false

def Apart (R Q : Board) (X : List Point) (c : Bool) :=
  ∀ p, p∉X → (R p ^^ c)=Q p

variable {R Q : Board} {s t : State} {a b : Nat} {X : List Point} {c : Bool}

theorem turned (R : Board) (s : State) (i : Nat) :
    interpret R (view s i) (signal R s i)=readColor s i := by
  simp [interpret,view,signal]

theorem next (R : Board) (s : State) (i : Nat) :
    advance R (view s i) (signal R s i)=view s (i+1) := by
  rw [advance,turned]
  rfl

theorem follow (h : view s a=view t b)
    (he : ∀ i, signal R s (a+i)=signal R t (b+i)) (i : Nat) :
    view s (a+i)=view t (b+i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,←next R,←next R t,ih,he]

theorem direction {u v : Direction}
    (ha : u.horizontal=v.horizontal) (hs : sign u=sign v) : u=v := by
  cases u <;> cases v <;> simp_all [Direction.horizontal,sign]

theorem same_pose (h : (run s a).pos=(run s b).pos)
    (hs : sign (run s a).dir=sign (run s b).dir) :
    view s a=view s b :=
  Prod.ext h (direction (same_cell_same_axis s h) hs)

theorem reads (s : State) : signal plain s=readColor s := by
  funext i
  simp [signal,plain]

theorem reverse (h : Apart R Q X c) : Apart Q R X c := by
  intro p hp
  rw [←h p hp,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem outside (h : Apart R Q X c) (hp : (run s a).pos∉X) :
    (signal R s a ^^ c)=signal Q s a := by
  rw [signal,signal,Bool.xor_assoc,h _ hp]

end LangtonsAnt.SignTrace
