import LangtonsAnt

/-!
# The column law

`S_x` is the sum of `(-1)^(x+y)` over the black squares of column `x`. If the ant starts and ends outside
the column, `S_x` changes by 0 mod 4 when it ends on the side where it started, and by 2 mod 4 when it ends
on the other side (`column_law_same_side`, `column_law_crossing`). The board is arbitrary (it may be infinite);
`S_x` is taken over any finite interval of rows that contains the rows visited in that column.
-/

namespace LangtonsAnt.ColumnLaw

/-- `(-1)^(x+y)`. -/
def sgn (p : Point) : Int := if (p.1 + p.2) % 2 = 0 then 1 else -1

/-- Change of the signed sum when the square under the ant is flipped. -/
def change (b : Board) (p : Point) : Int := if b p then -sgn p else sgn p

/-- What the next step adds to the charge of column `X`. -/
def flux (X : Int) (s : State) : Int := if s.pos.1 = X then change s.board s.pos else 0

/-- Potential whose increments are the fluxes, modulo 4. -/
def pot (X : Int) (s : State) : Int :=
  if X < s.pos.1 then 0 else if s.pos.1 < X then 2 else
    match s.dir with
    | .west => 0
    | .east => 2
    | .north => -sgn s.pos
    | .south => sgn s.pos

theorem pot_step (X : Int) (s : State) : (pot X (step s) - pot X s - flux X s) % 4 = 0 := by
  obtain ⟨b, ⟨x, y⟩, d⟩ := s
  cases d <;> cases hb : b (x, y) <;>
    simp only [pot, flux, change, step, turn, move, Direction.left, Direction.right, hb, sgn,
      ite_true, ite_false, Bool.false_eq_true] <;>
    (repeat' split) <;> omega

def fluxSum (X : Int) (s : State) : Nat → Int
  | 0 => 0
  | n + 1 => fluxSum X s n + flux X (run s n)

theorem pot_run (X : Int) (s : State) (n : Nat) :
    (pot X (run s n) - pot X s - fluxSum X s n) % 4 = 0 := by
  induction n with
  | zero => simp [fluxSum]
  | succ n ih =>
    have h := pot_step X (run s n)
    simp only [fluxSum, run_succ]
    omega

/-- Signed number of black squares of column `X` in the `N` rows `a, a+1, ...`. -/
def charge (b : Board) (X a : Int) : Nat → Int
  | 0 => 0
  | N + 1 => charge b X a N + if b (X, a + N) then sgn (X, a + N) else 0

theorem charge_flip_out (b : Board) (p : Point) (X a : Int) (N : Nat)
    (h : p.1 ≠ X ∨ p.2 < a ∨ a + N ≤ p.2) : charge (flip b p) X a N = charge b X a N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hne : ((X, a + (N : Int)) : Point) ≠ p := by
      intro he
      have h1 : p.1 = X := by rw [← he]
      have h2 : p.2 = a + N := by rw [← he]
      omega
    simp only [charge, flip_other b hne]
    rw [ih (by omega)]

theorem charge_flip_in (b : Board) (p : Point) (X a : Int) (N : Nat)
    (hx : p.1 = X) (h1 : a ≤ p.2) (h2 : p.2 < a + N) :
    charge (flip b p) X a N = charge b X a N + change b p := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hy : p.2 = a + N
    · have hp : p = (X, a + (N : Int)) := Prod.ext hx hy
      simp only [charge]
      rw [charge_flip_out b p X a N (by omega), ← hp, flip_same]
      cases hb : b p <;> simp [change, hb] <;> omega
    · have hne : ((X, a + (N : Int)) : Point) ≠ p := by
        intro he
        exact hy (by rw [← he])
      simp only [charge, flip_other b hne]
      rw [ih (by omega)]
      omega

/-- The rows visited in column `X` during the first `n` steps lie in `[a, a+N)`. -/
def Covers (s : State) (n : Nat) (X a : Int) (N : Nat) : Prop :=
  ∀ k < n, (run s k).pos.1 = X → a ≤ (run s k).pos.2 ∧ (run s k).pos.2 < a + N

theorem charge_run (s : State) (n : Nat) (X a : Int) (N : Nat) (h : Covers s n X a N) :
    charge (run s n).board X a N = charge s.board X a N + fluxSum X s n := by
  induction n with
  | zero => simp [fluxSum]
  | succ n ih =>
    have ih := ih (fun k hk => h k (by omega))
    have hb : (run s (n + 1)).board = flip (run s n).board (run s n).pos := rfl
    rw [hb]
    by_cases hx : (run s n).pos.1 = X
    · obtain ⟨h1, h2⟩ := h n (by omega) hx
      rw [charge_flip_in _ _ X a N hx h1 h2, ih]
      simp only [fluxSum, flux, hx, ite_true]
      omega
    · rw [charge_flip_out _ _ X a N (Or.inl hx), ih]
      simp only [fluxSum, flux, hx, ite_false]
      omega

theorem column_law (s : State) (n : Nat) (X a : Int) (N : Nat) (h : Covers s n X a N) :
    (charge (run s n).board X a N - charge s.board X a N - (pot X (run s n) - pot X s)) % 4 = 0 := by
  have h1 := charge_run s n X a N h
  have h2 := pot_run X s n
  omega

/-- From the right of the column to its left (one lap along a wall): the charge changes by 2 mod 4. -/
theorem column_law_crossing (s : State) (n : Nat) (X a : Int) (N : Nat) (h : Covers s n X a N)
    (hs : X < s.pos.1) (he : (run s n).pos.1 < X) :
    (charge (run s n).board X a N - charge s.board X a N) % 4 = 2 := by
  have h1 := column_law s n X a N h
  have p1 : pot X s = 0 := by simp [pot, hs]
  have p2 : pot X (run s n) = 2 := by
    simp only [pot]; rw [ite_eq_right (by omega), ite_eq_left he]
  omega

/-- Back on the right side: the charge is unchanged mod 4. -/
theorem column_law_same_side (s : State) (n : Nat) (X a : Int) (N : Nat) (h : Covers s n X a N)
    (hs : X < s.pos.1) (he : X < (run s n).pos.1) :
    (charge (run s n).board X a N - charge s.board X a N) % 4 = 0 := by
  have h1 := column_law s n X a N h
  have p1 : pot X s = 0 := by simp [pot, hs]
  have p2 : pot X (run s n) = 0 := by simp [pot, he]
  omega

end LangtonsAnt.ColumnLaw

#print axioms LangtonsAnt.ColumnLaw.column_law_crossing
#print axioms LangtonsAnt.ColumnLaw.column_law_same_side
