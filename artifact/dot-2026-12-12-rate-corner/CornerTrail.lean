import OddTwentyThree

/-!
# Alternating arrivals and moving rectangles for arbitrary odd gaps
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner

/-- false: eastern edge, true: southern edge. -/
def face (b : Bool) := if b then Direction.south else Direction.east

def nextX (b : Bool) (X : Int) := if b then X+1 else X

def nextY (b : Bool) (Y : Int) := if b then Y else Y-1

def delay (m : Nat) := 2*m+1

structure Start (b : Bool) (s : State) (X Y : Int) : Prop where
  heading : s.dir=face b
  onEdge : if b then s.pos.2=Y else s.pos.1=X
  white : ∀ p : Point, (if b then p.2≤Y else X≤p.1) → s.board p=false

structure Interval (m : Nat) (b : Bool) (s : State) (X Y : Int)
    : Prop extends Start b s X Y where
  inside : ∀ i<delay m, (run s i).pos.1≤X ∧ Y≤(run s i).pos.2
  after : Start (!b) (run s (delay m)) (nextX b X) (nextY b Y)

inductive Trail (m : Nat) : Bool → State → Int → Int → Nat → Prop
  | empty {b s X Y} : Trail m b s X Y 0
  | add {b s X Y n} (h : Interval m b s X Y)
      (r : Trail m (!b) (run s (delay m)) (nextX b X) (nextY b Y) n) :
      Trail m b s X Y (n+1)

variable {v : View} {m t q n : Nat} {b : Bool}

theorem start (hl : v.Legit) (h : v.front t) (hh : v.facing t=face b) :
    Start b (run v.s (t+1)) (v.hi (t+1)) (v.yaw.lo (t+1)) := by
  refine ⟨hh,?_,?_⟩
  · cases b
    · exact (View.east_beat h hh).2.2
    have he := (View.south_beat h hh).2.2
    rw [View.yaw_x] at he
    exact he
  intro p hp
  apply View.blank_corner hl
  cases b
  · exact .inl ((View.east_beat h hh).1 ▸ hp)
  have he := (View.south_beat h hh).2.1
  change p.2≤v.yaw.lo (t+1) at hp
  right;omega

private theorem step_fronts (p : v.Gaps t q (n+1)) (hq : 0<q)
    (hh : v.facing (t+q)=face (!b)) :
    v.hi (t+q+1)=nextX b (v.hi (t+1)) ∧
    v.yaw.lo (t+q+1)=nextY b (v.yaw.lo (t+1)) := by
  have hs := p.between 0 (q-1) (by omega) (by omega)
  rw [Nat.mul_zero,Nat.add_zero,show t+1+(q-1)=t+q by omega] at hs
  cases b
  · have he := View.south_beat p.tail.first hh
    exact ⟨he.1.trans hs.1,he.2.1.trans (congrArg (·-1) hs.2)⟩
  have he := View.east_beat p.tail.first hh
  exact ⟨he.1.trans (congrArg (·+1) hs.1),he.2.1.trans hs.2⟩

theorem interval (hl : v.Legit) (p : v.Gaps t (delay m) (n+1))
    (h : v.facing t=face b) (hh : v.facing (t+delay m)=face (!b)) :
    Interval m b (run v.s (t+1)) (v.hi (t+1)) (v.yaw.lo (t+1)) := by
  refine ⟨start hl p.first h,?_,?_⟩
  · intro i hi
    have he := p.between 0 i (by omega) hi
    rw [Nat.mul_zero,Nat.add_zero] at he
    have hx := (v.head_in (t+1+i)).2
    have hy := (v.yaw.head_in (t+1+i)).1
    rw [he.1] at hx
    rw [he.2,View.yaw_x] at hy
    rw [←run_add]
    exact ⟨hx,hy⟩
  have hr := step_fronts p (by unfold delay;omega) hh
  rw [←run_add,Nat.add_right_comm,←hr.1,←hr.2]
  exact start hl p.tail.first hh

theorem trail (hl : v.Legit) (hw : v.Broad t (delay m))
    (p : v.Gaps t (delay m) (n+1)) (h : v.facing t=face b)
    (hh : v.facing (t+delay m)=face (!b)) :
    Trail m b (run v.s (t+1)) (v.hi (t+1)) (v.yaw.lo (t+1)) (n+1) := by
  induction n generalizing b t with
  | zero => exact .add (interval hl p h hh) .empty
  | succ n ih =>
    apply Trail.add (interval hl p h hh)
    have hr := step_fronts p (by unfold delay;omega) hh
    rw [←run_add,Nat.add_right_comm,←hr.1,←hr.2]
    apply ih (v.broad_mono hw (Nat.le_add_right _ _)) p.tail hh
    rw [Bool.not_not,show t+delay m+delay m=t+2*delay m by omega]
    have hp := p.tail.tail.first
    rw [show t+delay m+delay m=t+2*delay m by omega] at hp
    cases b
    · exact v.same_east hw p.first hp h
    exact View.same_down hw p.first hp h

end LangtonsAnt.FinitePassage.Pulse.Corner

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.start
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.interval
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.trail
