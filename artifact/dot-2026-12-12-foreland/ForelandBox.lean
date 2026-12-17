import ForelandProfile

/-!
# Sup distance and the two-step cone

Both coordinates move by at most one in two updates because
the arrival axis alternates. Coordinates and differences are
signed before taking natural absolute values.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

def box (p q : Point) : Nat :=
  max (p.1-q.1).natAbs (p.2-q.2).natAbs

theorem triangle (p q r : Point) : box p r≤box p q+box q r := by
  have seg (x y z : Int) : (x-z).natAbs≤(x-y).natAbs+(y-z).natAbs := by
    rw [show x-z=(x-y)+(y-z) by omega]
    exact Int.natAbs_add_le _ _
  unfold box
  exact Nat.max_le.mpr
    ⟨Nat.le_trans (seg p.1 q.1 r.1) (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
     Nat.le_trans (seg p.2 q.2 r.2) (Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩

theorem neighbor (p : Point) (d : Direction) : box (move p d) p≤1 := by
  cases d <;> simp only [box,move] <;> omega

theorem pair (p : Point) (d : Direction) (b : Bool) :
    box (move (move p d) (turn b d)) p≤1 := by
  cases d <;> cases b <;>
    simp only [box,move,turn,Direction.right,Direction.left,Bool.false_eq_true,↓reduceIte] <;> omega

theorem double (s : State) (i : Nat) :
    box (run s (i+2)).pos (run s i).pos≤1 :=
  pair _ (turn (readColor s i) (run s i).dir) (readColor s (i+1))

theorem reach (s : State) (n : Nat) : box (run s n).pos s.pos≤(n+1)/2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [box]
    | 1 => exact neighbor _ (turn (readColor s 0) s.dir)
    | i+2 =>
      have k := ih i (by omega)
      have x := double s i
      have q := triangle (run s (i+2)).pos (run s i).pos s.pos
      omega

#print axioms triangle
#print axioms neighbor
#print axioms pair
#print axioms double
#print axioms reach
end LangtonsAnt.Foreland
