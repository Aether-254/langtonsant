import SnowCheck

/-!
# A discrete angular lift using a half-grid ray

Use the north ray x = −1/2, y > 0 in integer chord space. A
horizontal unit step never has an endpoint on this ray. For a
chord square in which every vertex is nonzero, both routes around
the square have exactly the same signed number of crossings.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding

def neg : Direction → Direction
  | .north => .south
  | .south => .north
  | .east => .west
  | .west => .east

def label : Direction → Int
  | .north => 0
  | .east => 1
  | .south => 2
  | .west => 3

def weight (b : Bool) : Int := if b then -1 else 1

def unit (d : Direction) := move (0,0) d

/-- Positive = clockwise. At y=0 this crossing count is zero. -/
def cross (z : Point) : Direction → Int
  | .east => if z.1= -1 ∧ 0<z.2 then 1 else 0
  | .west => if z.1=0 ∧ 0<z.2 then -1 else 0
  | _ => 0

def gap (p q : Point) : Point := (q.1-p.1,q.2-p.2)

theorem gap_zero (p q : Point) : gap p q=(0,0) ↔ p=q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨a,b⟩ := q
  simp [gap] <;> omega

theorem gap_right (p q : Point) (d : Direction) :
    gap p (move q d)=move (gap p q) d := by
  cases d <;> simp [gap,move] <;> omega

theorem gap_left (p q : Point) (d : Direction) :
    gap (move p d) q=move (gap p q) (neg d) := by
  cases d <;> simp [gap,neg,move] <;> omega

theorem corner (d : Direction) (b : Bool) :
    weight b = label (turn b d)-label d+
      4*(cross (unit d) (turn b d)+cross (move (unit d) (turn b d)) (neg d)) := by
  cases d <;> cases b <;> rfl

theorem label_range (d : Direction) : 0≤label d ∧ label d≤3 := by
  cases d <;> decide

theorem weight_upper (b : Bool) : weight b≤1 := by cases b <;> decide

set_option maxHeartbeats 900000 in
theorem curl (z : Point) (d e : Direction) (a : z≠(0,0))
    (b : move z d≠(0,0)) (c : move z e≠(0,0))
    (h : move (move z d) e≠(0,0)) :
    cross z d+cross (move z d) e=cross z e+cross (move z e) d := by
  obtain ⟨x,y⟩ := z
  cases d <;> cases e <;> simp [cross,move] at a b c h ⊢
  all_goals (repeat' split) <;> omega

/-- A path does not need a board. At each internal vertex i+1 it
turns according to the bit b(i+1). No relation is imposed on b(0). -/
structure Path where
  p : Nat → Point
  d : Nat → Direction
  b : Nat → Bool
  walk : ∀ i, p (i+1)=move (p i) (d i)
  bend : ∀ i, d (i+1)=turn (b (i+1)) (d i)

def Path.Simple (s : Path) (N : Nat) := ∀ i j, i<j → j<N → s.p i≠s.p j

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f+f n

theorem total_head (n : Nat) (f : Nat → Int) :
    total (n+1) f=f 0+total n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total (n+1) f + f (n+1)=f 0+(total n (fun i => f (i+1))+f (n+1))
    rw [ih,Int.add_assoc]

#print axioms corner
#print axioms curl
end LangtonsAnt.Oblique.Clock.Snow.Winding
