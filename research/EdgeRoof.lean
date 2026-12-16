import EdgeFlow

/-!
Fresh triangle on the north-east side of o. Only the line just above
it must be absent; the ant can use arbitrary heights in distant columns.
Each transition pays separately for the west and south edges of o.
-/
namespace LangtonsAnt.Oblique.Flow.Roof
open DiagonalStrip

def rel (o p : Point) : Point := (p.1-o.1,p.2-o.2)

def inside (n : Nat) (p : Point) := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ weight p ≤ n

instance (n : Nat) (p : Point) : Decidable (inside n p) := by unfold inside;infer_instance

def above (n : Nat) (p : Point) := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ weight p = n+1

instance (n : Nat) (p : Point) : Decidable (above n p) := by unfold above;infer_instance

structure Fresh (s : State) (o : Point) (n : Nat) : Prop where
  start : ¬inside n (rel o s.pos)
  blank : ∀ p, inside n (rel o p) → s.board p=false
  roof : ∀ i, ¬above n (rel o (run s i).pos)

def horizontal (u : Bool) := if u then Direction.west else Direction.south

def charge (u : Bool) (p : Point) (d e : Direction) : Nat :=
  if p=(0,0) then
    if u then (if d=.east ∨ e=.west then 1 else 0)
    else (if d=.north ∨ e=.south then 1 else 0)
  else 0

def fee (u : Bool) (o : Point) (s : State) := charge u (rel o s.pos) s.dir (step s).dir

def paid (u : Bool) (s : State) (o : Point) : Nat → Nat
  | 0 => 0
  | k+1 => paid u s o k + fee u o (run s k)

variable {s : State} {o : Point} {n i : Nat}

theorem zero_iff (o p : Point) : rel o p=(0,0) ↔ p=o := by
  simp only [rel,Prod.ext_iff];omega

theorem no_fee (u : Bool) (h : ¬inside n (rel o s.pos)) : fee u o s = 0 := by
  have he : rel o s.pos ≠ (0,0) := by
    intro hq
    rw [hq] at h
    exact (h (by simp [inside,weight])).elim
  simp [fee,charge,he]

theorem full_bound (u : Bool) (h : s.pos ≠ o) (i : Nat) :
    full s o (move o (horizontal u)) i ≤ paid u s o (i+1) := by
  induction i with
  | zero => simp [full,h,count]
  | succ i ih =>
    rw [paid]
    by_cases hp : (run s (i+1)).pos=o
    · rw [full_hit hp]
      apply Nat.add_le_add ih
      have hm : move (run s i).pos (run s (i+1)).dir=o := hp
      have hx : (run s (i+2)).pos=move o (step (run s (i+1))).dir := by rw [←hp];rfl
      rw [hx,fee,charge,ite_eq_left ((zero_iff _ _).mpr hp)]
      have ht : (step (run s (i+1))).dir =
          turn ((run s (i+1)).board (run s (i+1)).pos) (run s (i+1)).dir := rfl
      rw [ht,←hm]
      generalize (run s i).pos = p
      generalize (run s (i+1)).dir = d
      generalize (run s (i+1)).board (run s (i+1)).pos = b
      obtain ⟨x,y⟩ := p
      cases u <;> cases d <;> cases b <;>
        simp (disch:=omega) [pair,horizontal,turn,move,Direction.left,Direction.right,
          Prod.ext_iff,ite_eq_right]
    · rw [full_miss hp]
      omega

theorem count_bound (u : Bool) (h : s.pos ≠ o) (i : Nat) :
    count s o (move o (horizontal u)) i ≤ paid u s o (i+1) :=
  Nat.le_trans (sandwich _ _ _ _).1 (full_bound u h i)

#print axioms count_bound
end LangtonsAnt.Oblique.Flow.Roof
