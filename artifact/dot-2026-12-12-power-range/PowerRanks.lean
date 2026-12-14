import DiagonalStripVisits

/-!
# Discrete ranks across a strictly increasing chain

Between successive anchors a coordinate rank jumps by at most one per unit step.
A north-west step therefore increases the vertical-minus-horizontal rank gap by
at most one. No path disjointness is assumed.
-/

namespace LangtonsAnt.RangePower

def rank (a : Nat → Int) : Nat → Int → Nat
  | 0, _ => 0
  | k+1, x => if a k ≤ x then k+1 else rank a k x

def Inc (a : Nat → Int) (k : Nat) : Prop :=
  ∀ i j, i < j → j ≤ k → a i < a j

variable {a : Nat → Int} {k i : Nat} {x y : Int}

private theorem rank_le (a : Nat → Int) (k : Nat) (x : Int) : rank a k x ≤ k := by
  induction k with
  | zero => simp [rank]
  | succ k ih => rw [rank]; split <;> omega

theorem rank_mono (a : Nat → Int) (k : Nat) (h : x ≤ y) : rank a k x ≤ rank a k y := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := rank_le a k y
    rw [rank, rank]
    split <;> split <;> omega

theorem Inc.at_anchor (h : Inc a k) (hi : i ≤ k) : rank a (k+1) (a i) = i+1 := by
  induction k with
  | zero =>
    have hi' : i=0 := by omega
    simp [hi',rank]
  | succ k ih =>
    by_cases he : i=k+1
    · rw [he,rank,ite_eq_left (Int.le_refl _)]
    · rw [rank,ite_eq_right (Int.not_le_of_gt (h i (k+1) (by omega) (by omega)))]
      exact ih (fun i j h₁ h₂ => h i j h₁ (by omega)) (by omega)

theorem Inc.unit (h : Inc a k) (x : Int) :
    rank a (k+1) (x+1) ≤ rank a (k+1) x + 1 := by
  induction k with
  | zero => have := rank_le a (0+1) (x+1); omega
  | succ k ih =>
    have h' : Inc a k := fun i j h₁ h₂ => h i j h₁ (by omega)
    have hu := ih h'
    have hl := h k (k+1) (by omega) (by omega)
    rw [rank, rank.eq_2 a x (k+1)]
    by_cases hx : a (k+1) ≤ x
    · rw [ite_eq_left hx,ite_eq_left (by omega)]; omega
    rw [ite_eq_right hx]
    split
    · rw [rank.eq_2 a x k,ite_eq_left (by omega)]; omega
    · exact hu

structure Ladder (f : Nat → Point) (k : Nat) : Prop where
  x : Inc (fun j => (f j).1) k
  y : Inc (fun j => (f j).2) k

def rx (f : Nat → Point) (k : Nat) (p : Point) :=
  rank (fun j => (f j).1) (k+1) p.1

def ry (f : Nat → Point) (k : Nat) (p : Point) :=
  rank (fun j => (f j).2) (k+1) p.2

def gap (f : Nat → Point) (k : Nat) (p : Point) := ry f k p - rx f k p

def NW (p q : Point) : Prop :=
  (q.1 = p.1-1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2+1)

variable {f : Nat → Point} {p q : Point}

theorem Ladder.mono (h : Ladder f k) {j : Nat} (hij : i ≤ j) (hj : j ≤ k) :
    (f i).1 ≤ (f j).1 ∧ (f i).2 ≤ (f j).2 := by
  rcases Nat.eq_or_lt_of_le hij with he | hl
  · simp [he]
  · exact ⟨Int.le_of_lt (h.x _ _ hl hj),Int.le_of_lt (h.y _ _ hl hj)⟩

theorem Ladder.at_anchor (h : Ladder f k) (hi : i ≤ k) :
    rx f k (f i) = i+1 ∧ ry f k (f i) = i+1 :=
  ⟨h.x.at_anchor hi, h.y.at_anchor hi⟩

theorem Ladder.nw (h : Ladder f k) (hn : NW p q) :
    gap f k q ≤ gap f k p + 1 := by
  unfold gap rx ry
  rcases hn with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have hu := h.x.unit q.1
    rw [show q.1+1=p.1 by omega] at hu
    rw [hy]
    omega
  · have hu := h.y.unit p.2
    rw [hx,hy]
    omega

end LangtonsAnt.RangePower
