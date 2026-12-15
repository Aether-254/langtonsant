import LangtonsAnt

/-!
# Motion determines every arrival heading, but not the initial one

The first step uses the first color and the incoming heading. After
that, successive positions determine all headings and read colors.
A translating position sequence therefore forces full pose
translation from time one, not automatically from time zero.
-/
namespace LangtonsAnt.Pigment.Compass
variable {s t : State} {n k P : Nat} {v : Point}

def bearing (a b : Point) : Direction :=
  if a.1<b.1 then .east else if b.1<a.1 then .west
  else if a.2<b.2 then .north else .south

def color (before after : Direction) : Bool := decide (before.left=after)

theorem bearing_move (p : Point) (d : Direction) : bearing p (move p d)=d := by
  cases d <;> simp [bearing,move, show p.2<p.2+1 by omega,
    show p.1<p.1+1 by omega,show ¬p.2<p.2-1 by omega,
    show ¬p.1<p.1-1 by omega,show p.1-1<p.1 by omega]

theorem color_turn (b : Bool) (d : Direction) : color d (turn b d)=b := by
  cases d <;> cases b <;> rfl

theorem leg (s : State) (n : Nat) :
    bearing (run s n).pos (run s (n+1)).pos=(run s (n+1)).dir :=
  bearing_move _ _

theorem swing (s : State) (n : Nat) :
    color (run s n).dir (run s (n+1)).dir=readColor s n :=
  color_turn _ _

def TraceEq (s t : State) : Prop := ∀ k, (run s k).pos=(run t k).pos

theorem TraceEq.arrival (h : TraceEq s t) (l : 0<k) :
    (run s k).dir=(run t k).dir := by
  cases k with
  | zero => omega
  | succ j => rw [←leg,←leg,h j,h (j+1)]

theorem TraceEq.reads (h : TraceEq s t) (l : 0<k) :
    readColor s k=readColor t k := by
  rw [←swing,←swing,h.arrival l,h.arrival (Nat.succ_pos k)]

theorem TraceEq.initial (h : TraceEq s t) :
    readColor s 0=readColor t 0 ↔ s.dir=t.dir := by
  have m := h.arrival (show 0<1 by decide)
  change turn (readColor s 0) s.dir=turn (readColor t 0) t.dir at m
  cases a : readColor s 0 <;> cases b : readColor t 0 <;>
    cases c : s.dir <;> cases d : t.dir <;> simp_all [turn,Direction.left,Direction.right]

def PositionFrom (s : State) (P : Nat) (v : Point) : Prop :=
  ∀ n, (run s (n+P)).pos=((run s n).pos.1+v.1,(run s n).pos.2+v.2)

private theorem translated (a b v : Point) :
    bearing (a.1+v.1,a.2+v.2) (b.1+v.1,b.2+v.2)=bearing a b := by
  simp [bearing]

theorem PositionFrom.pose (h : PositionFrom s P v) : HighwayFrom s 1 P v := by
  intro n l
  refine ⟨h n,?_⟩
  cases n with
  | zero => omega
  | succ j =>
    rw [show j+1+P=j+P+1 by omega,←leg,←leg,show j+P+1=j+1+P by omega,
      h (j+1),h j,translated]

theorem exact_pose :
    HighwayFrom s 0 P v ↔ PositionFrom s P v ∧ (run s P).dir=s.dir := by
  constructor
  · intro h
    exact ⟨fun n => (h n (Nat.zero_le _)).1,by simpa using (h 0 (Nat.zero_le _)).2⟩
  rintro ⟨u,e⟩ n _
  cases n with
  | zero => exact ⟨u 0,by simpa using e⟩
  | succ n => exact u.pose _ (by omega)

theorem TraceEq.translated (h : TraceEq s t) (a : HighwayFrom s 0 P v) :
    PositionFrom t P v := by
  intro n
  rw [←h (n+P),←h n]
  exact (a n (Nat.zero_le _)).1

theorem TraceEq.full (h : TraceEq s t) (a : HighwayFrom s 0 P v) (p : 0<P) :
    HighwayFrom t 0 P v ↔ s.dir=t.dir := by
  rw [exact_pose,←h.arrival p,(exact_pose.mp a).2]
  exact and_iff_right (h.translated a)

#print axioms TraceEq.arrival
#print axioms TraceEq.reads
#print axioms TraceEq.initial
#print axioms PositionFrom.pose
#print axioms exact_pose
#print axioms TraceEq.translated
#print axioms TraceEq.full
end LangtonsAnt.Pigment.Compass
