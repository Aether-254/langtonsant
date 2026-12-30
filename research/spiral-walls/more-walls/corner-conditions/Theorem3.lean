/-!
# Theorem 3 of `corner-conditions/REPORT.md` — Pure-Kernel Lean 4 Formalization

Self-contained, pure-kernel Lean 4 formalization (zero `sorry`, zero `axiom`,
zero `native_decide`) of Theorem 3(a) and Theorem 3(b) for standard Langton's ant:
1. Global checkerboard parity invariant: `(x + y + dir) % 2` is constant.
2. Outermost NE diagonal (`x + y = M`):
   - First-visit entry heading (`E`), parity lock (`M ≡ I + 1 (mod 2)`), even jumps `M' - M`.
   - Single-visit black tip while `x + y ≤ M`.
   - Forced 6-step breakthrough motif `LRRRRL` advancing `M → M + 2`, leaving
     `(x, y), (x+1, y), (x+1, y+1)` black and `(x, y+1)` white, exiting at `(x-1, y+1)` heading `W`.
   - Forced 5-step continuation `RRRRL` when `(x-1, y+1)` is white, painting a second
     black tip `(x, y+2)` on `x + y = M + 2`.
3. Top-row (`y = Y`) Paint-or-Erase Domino Law (including Bartosz Naskręcki's `LL`
   erasure correction and explicit 3-square witness) and endpoint persistence.
-/

set_option autoImplicit false

namespace CornerConditions.Theorem3

inductive Dir where
  | N | E | S | W
  deriving DecidableEq, Repr

def Dir.toNat : Dir → Nat
  | .N => 0 | .E => 1 | .S => 2 | .W => 3

def Dir.turnRight : Dir → Dir
  | .N => .E | .E => .S | .S => .W | .W => .N

def Dir.turnLeft : Dir → Dir
  | .N => .W | .W => .S | .S => .E | .E => .N

def Dir.dx : Dir → Int
  | .N => 0 | .E => 1 | .S => 0 | .W => -1

def Dir.dy : Dir → Int
  | .N => 1 | .E => 0 | .S => -1 | .W => 0

abbrev Pos := Int × Int
abbrev Board := Pos → Bool

def Board.flip (b : Board) (p : Pos) : Board :=
  fun q => if q = p then !b p else b q

structure State where
  board : Board
  pos : Pos
  dir : Dir

def turnOf (c : Bool) (d : Dir) : Dir :=
  if c then d.turnLeft else d.turnRight

def step (s : State) : State :=
  let c := s.board s.pos
  let d' := turnOf c s.dir
  { board := s.board.flip s.pos
    pos := (s.pos.1 + d'.dx, s.pos.2 + d'.dy)
    dir := d' }

def run (s : State) : Nat → State
  | 0 => s
  | n + 1 => run (step s) n

theorem run_zero (s : State) : run s 0 = s := rfl

theorem run_succ (s : State) (n : Nat) : run s (n + 1) = step (run s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih => exact ih (step s)

theorem run_add (s : State) (m n : Nat) : run s (m + n) = run (run s m) n := by
  induction m generalizing s with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (step s)

/-! ## 1. Global Checkerboard Parity Invariant -/

def parity (s : State) : Int :=
  (s.pos.1 + s.pos.2 + (s.dir.toNat : Int)) % 2

theorem parity_step (s : State) : parity (step s) = parity s := by
  unfold parity step turnOf
  cases hdir : s.dir <;> cases hcol : s.board s.pos <;>
    simp [Dir.turnLeft, Dir.turnRight, Dir.dx, Dir.dy, Dir.toNat] <;> omega

theorem parity_run (s : State) (n : Nat) : parity (run s n) = parity s := by
  induction n with
  | zero => rfl
  | succ k ih => rw [run_succ, parity_step, ih]

/-! ## 2. Basic Board Flip Lemmas -/

theorem flip_self (b : Board) (p : Pos) : b.flip p p = !b p := by
  simp [Board.flip]

theorem flip_ne (b : Board) {p q : Pos} (h : q ≠ p) : b.flip p q = b q := by
  simp [Board.flip, h]

theorem board_preserved_if_unvisited (s : State) (q : Pos) (t : Nat)
    (hunv : ∀ k, k < t → (run s k).pos ≠ q) :
    (run s t).board q = s.board q := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [run_succ]
    have hne : (run s k).pos ≠ q := hunv k (Nat.lt_succ_self k)
    change ((run s k).board.flip (run s k).pos) q = s.board q
    rw [flip_ne _ (Ne.symm hne)]
    exact ih (fun j hj => hunv j (Nat.lt_trans hj (Nat.lt_succ_self k)))

/-! ## 3. Theorem 3(a): Outermost NE Diagonal (`x + y = M`) -/

def diag (p : Pos) : Int := p.1 + p.2

/-- If `run s (t + 1)` is on `x + y = M` and `run s t` has `x + y ≤ M`, then the entry
    heading at `t + 1` is `N` or `E`. -/
theorem entry_dir_on_max_diag (s : State) (M : Int) (t : Nat)
    (hprev : diag (run s t).pos ≤ M)
    (hcur : diag (run s (t + 1)).pos = M) :
    (run s (t + 1)).dir = .E ∨ (run s (t + 1)).dir = .N := by
  rw [run_succ] at hcur ⊢
  unfold diag at hprev hcur
  unfold step at hcur ⊢
  dsimp only at hcur ⊢
  cases hd : turnOf ((run s t).board (run s t).pos) (run s t).dir <;>
    simp [hd, Dir.dx, Dir.dy] at hcur ⊢ <;> omega

/-- **Theorem 3(a)(1): First-visit entry & parity lock on `x + y = M`.**
    If the ant visits a white square on `x + y = M` at time `t + 1` without ever exceeding `M`
    at `t` or `t + 2`, then it MUST enter heading `E`, paint it black, exit heading `S`,
    and satisfy the parity lock `M % 2 ≠ parity s` (i.e., `M ≡ I + 1 (mod 2)`). -/
theorem outermost_first_visit_and_parity_lock (s : State) (M : Int) (t : Nat)
    (hprev : diag (run s t).pos ≤ M)
    (hcur : diag (run s (t + 1)).pos = M)
    (hnext : diag (run s (t + 2)).pos ≤ M)
    (hwhite : (run s (t + 1)).board (run s (t + 1)).pos = false) :
    (run s (t + 1)).dir = .E ∧
    (run s (t + 2)).dir = .S ∧
    (run s (t + 2)).board (run s (t + 1)).pos = true ∧
    (M + 1) % 2 = parity s := by
  have hentry := entry_dir_on_max_diag s M t hprev hcur
  have hstep2 : run s (t + 2) = step (run s (t + 1)) := run_succ s (t + 1)
  rcases hentry with hE | hN
  · refine ⟨hE, ?_, ?_, ?_⟩
    · rw [hstep2]; simp [step, turnOf, hwhite, hE, Dir.turnRight]
    · rw [hstep2]; simp [step, flip_self, hwhite]
    · have hp := parity_run s (t + 1)
      rw [← hp]
      unfold parity
      unfold diag at hcur
      rw [hE]
      simp [Dir.toNat]
      omega
  · -- Heading N on white turns R to E, moving to x + y = M + 1 > M, contradiction!
    exfalso
    rw [hstep2] at hnext
    unfold diag at hcur
    unfold step diag turnOf at hnext
    rw [hwhite, hN] at hnext
    simp [Dir.turnRight, Dir.dx, Dir.dy] at hnext
    omega

/-- **Parity jump corollary:** Any two maxima `M, M'` satisfying the parity lock differ by an even integer. -/
theorem outermost_jump_even (I M M' : Int)
    (h1 : (M + 1) % 2 = I) (h2 : (M' + 1) % 2 = I) :
    (M' - M) % 2 = 0 := by
  omega

/-- **Theorem 3(a)(2): Single-visit black tip while `x + y ≤ M`.**
    Once a square `q` on `x + y = M` is black (with `M` satisfying the parity lock),
    any subsequent visit to `q` at `t + 1` (coming from `x + y ≤ M`) enters heading `E`
    and immediately breaks through to `x + y = M + 1` heading `N`. -/
theorem outermost_black_visit_breaks_through (s : State) (M : Int) (t : Nat)
    (hlock : (M + 1) % 2 = parity s)
    (hprev : diag (run s t).pos ≤ M)
    (hcur : diag (run s (t + 1)).pos = M)
    (hblack : (run s (t + 1)).board (run s (t + 1)).pos = true) :
    (run s (t + 1)).dir = .E ∧
    (run s (t + 2)).dir = .N ∧
    diag (run s (t + 2)).pos = M + 1 := by
  have hentry := entry_dir_on_max_diag s M t hprev hcur
  have hE : (run s (t + 1)).dir = .E := by
    rcases hentry with hE | hN
    · exact hE
    · exfalso
      have hp := parity_run s (t + 1)
      rw [← hlock] at hp
      unfold parity at hp
      unfold diag at hcur
      rw [hN] at hp
      simp [Dir.toNat] at hp
      omega
  refine ⟨hE, ?_, ?_⟩
  · rw [run_succ]; simp [step, turnOf, hblack, hE, Dir.turnLeft]
  · rw [run_succ]; unfold diag at hcur; unfold step diag turnOf
    rw [hblack, hE]; simp [Dir.turnLeft, Dir.dx, Dir.dy]; omega

/-- **Theorem 3(a)(3): Forced 6-step breakthrough motif `LRRRRL`.**
    Suppose at state `st`, the ant is at `(x, y)` facing `E` on a black square, and the three
    squares `(x, y + 1)`, `(x + 1, y + 1)`, `(x + 1, y)` (all on `x' + y' ≥ x + y + 1`) are white.
    Then the next 6 steps deterministically execute `LRRRRL`:
    - reads `(true, false, false, false, false, true)` (turns `L, R, R, R, R, L`),
    - visits `(x + 1, y + 1)` on `x' + y' = x + y + 2`,
    - ends at `(x - 1, y + 1)` facing `W`,
    - leaves `(x, y), (x + 1, y), (x + 1, y + 1)` black and `(x, y + 1)` white,
      without touching any other square. -/
theorem forced_breakthrough_LRRRRL (st : State) (x y : Int)
    (hpos : st.pos = (x, y))
    (hdir : st.dir = .E)
    (hb0 : st.board (x, y) = true)
    (hw1 : st.board (x, y + 1) = false)
    (hw2 : st.board (x + 1, y + 1) = false)
    (hw3 : st.board (x + 1, y) = false) :
    -- Turn colors read at steps 0..5 are (B, W, W, W, W, B) = LRRRRL
    (run st 0).board (run st 0).pos = true ∧
    (run st 1).board (run st 1).pos = false ∧
    (run st 2).board (run st 2).pos = false ∧
    (run st 3).board (run st 3).pos = false ∧
    (run st 4).board (run st 4).pos = false ∧
    (run st 5).board (run st 5).pos = true ∧
    -- Reaches diagonal M + 2 at step 2
    (run st 2).pos = (x + 1, y + 1) ∧
    -- Final pose after 6 steps
    (run st 6).pos = (x - 1, y + 1) ∧
    (run st 6).dir = .W ∧
    -- Exact board colors after 6 steps on the 2x2 block
    (run st 6).board (x, y) = true ∧
    (run st 6).board (x + 1, y) = true ∧
    (run st 6).board (x + 1, y + 1) = true ∧
    (run st 6).board (x, y + 1) = false ∧
    -- Every square outside {(x,y), (x,y+1), (x+1,y+1), (x+1,y)} is unchanged
    (∀ q : Pos, q ≠ (x, y) → q ≠ (x, y + 1) → q ≠ (x + 1, y + 1) → q ≠ (x + 1, y) →
      (run st 6).board q = st.board q) := by
  have ne01 : (x, y + 1) ≠ (x, y) := by intro h; injection h with _ h2; omega
  have ne02 : (x + 1, y + 1) ≠ (x, y) := by intro h; injection h with h1 _; omega
  have ne03 : (x + 1, y) ≠ (x, y) := by intro h; injection h with h1 _; omega
  have ne12 : (x + 1, y + 1) ≠ (x, y + 1) := by intro h; injection h with h1 _; omega
  have ne13 : (x + 1, y) ≠ (x, y + 1) := by intro h; injection h with h1 _; omega
  have ne23 : (x + 1, y) ≠ (x + 1, y + 1) := by intro h; injection h with _ h2; omega
  have h0 : run st 0 = st := rfl
  have h1 : run st 1 = { board := st.board.flip (x, y), pos := (x, y + 1), dir := .N } := by
    simp [run, step, turnOf, hpos, hdir, hb0, Dir.turnLeft, Dir.dx, Dir.dy]
  have h2 : run st 2 = { board := (st.board.flip (x, y)).flip (x, y + 1), pos := (x + 1, y + 1), dir := .E } := by
    rw [run_succ, h1]; simp [step, turnOf, Board.flip, ne01, hw1, Dir.turnRight, Dir.dx, Dir.dy]
  have h3 : run st 3 = { board := ((st.board.flip (x, y)).flip (x, y + 1)).flip (x + 1, y + 1), pos := (x + 1, y), dir := .S } := by
    rw [run_succ, h2]
    have hadd : y + 1 + -1 = y := by omega
    simp [step, turnOf, Board.flip, ne02, ne12, hw2, Dir.turnRight, Dir.dx, Dir.dy, hadd]
  have h4 : run st 4 = { board := (((st.board.flip (x, y)).flip (x, y + 1)).flip (x + 1, y + 1)).flip (x + 1, y), pos := (x, y), dir := .W } := by
    rw [run_succ, h3]
    have hadd : x + 1 + -1 = x := by omega
    simp [step, turnOf, Board.flip, ne03, ne13, ne23, hw3, Dir.turnRight, Dir.dx, Dir.dy, hadd]
  have h5 : run st 5 = { board := ((((st.board.flip (x, y)).flip (x, y + 1)).flip (x + 1, y + 1)).flip (x + 1, y)).flip (x, y), pos := (x, y + 1), dir := .N } := by
    rw [run_succ, h4]
    simp [step, turnOf, Board.flip, Ne.symm ne03, Ne.symm ne02, Ne.symm ne01, hb0, Dir.turnRight, Dir.dx, Dir.dy]
  have h6 : run st 6 = { board := (((((st.board.flip (x, y)).flip (x, y + 1)).flip (x + 1, y + 1)).flip (x + 1, y)).flip (x, y)).flip (x, y + 1), pos := (x - 1, y + 1), dir := .W } := by
    rw [run_succ, h5]
    have hsub : x + -1 = x - 1 := by omega
    simp [step, turnOf, Board.flip, ne01, Ne.symm ne13, Ne.symm ne12, hw1, Dir.turnLeft, Dir.dx, Dir.dy, hsub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h0, hpos, hb0]
  · simp [h1, Board.flip, ne01, hw1]
  · simp [h2, Board.flip, ne02, ne12, hw2]
  · simp [h3, Board.flip, ne03, ne13, ne23, hw3]
  · simp [h4, Board.flip, Ne.symm ne03, Ne.symm ne02, Ne.symm ne01, hb0]
  · simp [h5, Board.flip, ne01, Ne.symm ne13, Ne.symm ne12, hw1]
  · simp [h2]
  · simp [h6]
  · simp [h6]
  · simp [h6, Board.flip, Ne.symm ne01, Ne.symm ne03, Ne.symm ne02, hb0]
  · simp [h6, Board.flip, ne13, ne03, ne23, hw3]
  · simp [h6, Board.flip, ne12, ne02, Ne.symm ne23, hw2]
  · simp [h6, Board.flip, ne01, Ne.symm ne13, Ne.symm ne12, hw1]
  · intro q hq0 hq1 hq2 hq3
    simp [h6, Board.flip, hq0, hq1, hq2, hq3]

/-- **Theorem 3(a)(4): Forced 5-step continuation `RRRRL` painting a second tip on `M + 2`.**
    If after `LRRRRL` the ant is at `(x - 1, y + 1)` facing `W` and the four squares
    `(x - 1, y + 1)`, `(x - 1, y + 2)`, `(x, y + 2)`, `(x, y + 1)` are white,
    then the next 5 steps deterministically execute `RRRRL`, painting `(x, y + 2)` (a second
    distinct square on `x' + y' = x + y + 2`) black and exiting at `(x - 1, y)` facing `S`. -/
theorem forced_second_tip_RRRRL (st : State) (x y : Int)
    (hpos : st.pos = (x - 1, y + 1))
    (hdir : st.dir = .W)
    (hw0 : st.board (x - 1, y + 1) = false)
    (hw1 : st.board (x - 1, y + 2) = false)
    (hw2 : st.board (x, y + 2) = false)
    (hw3 : st.board (x, y + 1) = false) :
    (run st 0).board (run st 0).pos = false ∧
    (run st 1).board (run st 1).pos = false ∧
    (run st 2).board (run st 2).pos = false ∧
    (run st 3).board (run st 3).pos = false ∧
    (run st 4).board (run st 4).pos = true ∧
    (run st 2).pos = (x, y + 2) ∧
    (run st 5).pos = (x - 1, y) ∧
    (run st 5).dir = .S ∧
    (run st 5).board (x, y + 2) = true ∧
    (run st 5).board (x + 1, y + 1) = st.board (x + 1, y + 1) ∧
    (x, y + 2) ≠ (x + 1, y + 1) := by
  have ne01 : (x - 1, y + 2) ≠ (x - 1, y + 1) := by intro h; injection h with _ h2; omega
  have ne02 : (x, y + 2) ≠ (x - 1, y + 1) := by intro h; injection h with h1 _; omega
  have ne03 : (x, y + 1) ≠ (x - 1, y + 1) := by intro h; injection h with h1 _; omega
  have ne12 : (x, y + 2) ≠ (x - 1, y + 2) := by intro h; injection h with h1 _; omega
  have ne13 : (x, y + 1) ≠ (x - 1, y + 2) := by intro h; injection h with h1 _; omega
  have ne23 : (x, y + 1) ≠ (x, y + 2) := by intro h; injection h with _ h2; omega
  have ne_tip0 : (x + 1, y + 1) ≠ (x - 1, y + 1) := by intro h; injection h with h1 _; omega
  have ne_tip1 : (x + 1, y + 1) ≠ (x - 1, y + 2) := by intro h; injection h with h1 _; omega
  have ne_tip2 : (x + 1, y + 1) ≠ (x, y + 2) := by intro h; injection h with h1 _; omega
  have ne_tip3 : (x + 1, y + 1) ≠ (x, y + 1) := by intro h; injection h with h1 _; omega
  have h1 : run st 1 = { board := st.board.flip (x - 1, y + 1), pos := (x - 1, y + 2), dir := .N } := by
    have ha : y + 1 + 1 = y + 2 := by omega
    simp [run, step, turnOf, hpos, hdir, hw0, Dir.turnRight, Dir.dx, Dir.dy, ha]
  have h2 : run st 2 = { board := (st.board.flip (x - 1, y + 1)).flip (x - 1, y + 2), pos := (x, y + 2), dir := .E } := by
    rw [run_succ, h1]
    have ha : x - 1 + 1 = x := by omega
    simp [step, turnOf, Board.flip, ne01, hw1, Dir.turnRight, Dir.dx, Dir.dy, ha]
  have h3 : run st 3 = { board := ((st.board.flip (x - 1, y + 1)).flip (x - 1, y + 2)).flip (x, y + 2), pos := (x, y + 1), dir := .S } := by
    rw [run_succ, h2]
    have ha : y + 2 + -1 = y + 1 := by omega
    simp [step, turnOf, Board.flip, ne02, ne12, hw2, Dir.turnRight, Dir.dx, Dir.dy, ha]
  have h4 : run st 4 = { board := (((st.board.flip (x - 1, y + 1)).flip (x - 1, y + 2)).flip (x, y + 2)).flip (x, y + 1), pos := (x - 1, y + 1), dir := .W } := by
    rw [run_succ, h3]
    have ha : x + -1 = x - 1 := by omega
    simp [step, turnOf, Board.flip, ne03, ne13, ne23, hw3, Dir.turnRight, Dir.dx, Dir.dy, ha]
  have h5 : run st 5 = { board := ((((st.board.flip (x - 1, y + 1)).flip (x - 1, y + 2)).flip (x, y + 2)).flip (x, y + 1)).flip (x - 1, y + 1), pos := (x - 1, y), dir := .S } := by
    rw [run_succ, h4]
    have ha : y + 1 + -1 = y := by omega
    simp [step, turnOf, Board.flip, Ne.symm ne03, Ne.symm ne02, Ne.symm ne01, hw0, Dir.turnLeft, Dir.dx, Dir.dy, ha]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [run, hpos, hw0]
  · simp [h1, Board.flip, ne01, hw1]
  · simp [h2, Board.flip, ne02, ne12, hw2]
  · simp [h3, Board.flip, ne03, ne13, ne23, hw3]
  · simp [h4, Board.flip, Ne.symm ne03, Ne.symm ne02, Ne.symm ne01, hw0]
  · simp [h2]
  · simp [h5]
  · simp [h5]
  · simp [h5, Board.flip, ne02, ne12, Ne.symm ne23, hw2]
  · simp [h5, Board.flip, ne_tip0, ne_tip1, ne_tip2, ne_tip3]
  · exact Ne.symm ne_tip2

/-! ## 4. Theorem 3(b): Corrected Top-Row Paint-or-Erase Domino Law (`y = Y`) -/

/-- **Theorem 3(b): Top-row excursion dichotomy (`RR` paint or `LL` erase).**
    If the ant enters `(x, Y)` heading `N` at state `st`, and does not enter row `Y + 1`
    within the next 2 steps (`(run st 2).pos.2 ≤ Y`), then EITHER:
    - **Paint (`RR`)**: both `(x, Y)` and `(x + 1, Y)` were white, both become black,
      and the ant exits at `(x + 1, Y - 1)` heading `S` (with `(x + Y) % 2 = parity st`); OR
    - **Erase (`LL`)**: both `(x, Y)` and `(x - 1, Y)` were black, both become white,
      and the ant exits at `(x - 1, Y - 1)` heading `S`. -/
theorem top_row_excursion_dichotomy (st : State) (x Y : Int)
    (hpos : st.pos = (x, Y))
    (hdir : st.dir = .N)
    (hstay2 : (run st 2).pos.2 ≤ Y) :
    (st.board (x, Y) = false ∧
     st.board (x + 1, Y) = false ∧
     (run st 2).pos = (x + 1, Y - 1) ∧
     (run st 2).dir = .S ∧
     (run st 2).board (x, Y) = true ∧
     (run st 2).board (x + 1, Y) = true ∧
     (x + Y) % 2 = parity st)
    ∨
    (st.board (x, Y) = true ∧
     st.board (x - 1, Y) = true ∧
     (run st 2).pos = (x - 1, Y - 1) ∧
     (run st 2).dir = .S ∧
     (run st 2).board (x, Y) = false ∧
     (run st 2).board (x - 1, Y) = false) := by
  cases hc0 : st.board (x, Y)
  · -- White entry: turns R to E, moves to (x+1, Y)
    left
    have ne01 : (x + 1, Y) ≠ (x, Y) := by intro h; injection h with h1 _; omega
    have h1 : run st 1 = { board := st.board.flip (x, Y), pos := (x + 1, Y), dir := .E } := by
      simp [run, step, turnOf, hpos, hdir, hc0, Dir.turnRight, Dir.dx, Dir.dy]
    cases hc1 : st.board (x + 1, Y)
    · have h2 : run st 2 = { board := (st.board.flip (x, Y)).flip (x + 1, Y), pos := (x + 1, Y - 1), dir := .S } := by
        rw [run_succ, h1]
        have hs : Y + -1 = Y - 1 := by omega
        simp [step, turnOf, Board.flip, ne01, hc1, Dir.turnRight, Dir.dx, Dir.dy, hs]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simp [h2]
      · simp [h2]
      · simp [h2, Board.flip, Ne.symm ne01, hc0]
      · simp [h2, Board.flip, ne01, hc1]
      · unfold parity; rw [hpos, hdir]; simp [Dir.toNat]
    · -- If (x+1, Y) were black, entering E turns L to N, entering (x+1, Y+1)!
      exfalso
      rw [run_succ, h1] at hstay2
      simp [step, turnOf, Board.flip, ne01, hc1, Dir.turnLeft, Dir.dx, Dir.dy] at hstay2
      omega
  · -- Black entry: turns L to W, moves to (x-1, Y)
    right
    have ne01 : (x - 1, Y) ≠ (x, Y) := by intro h; injection h with h1 _; omega
    have h1 : run st 1 = { board := st.board.flip (x, Y), pos := (x - 1, Y), dir := .W } := by
      have hs : x + -1 = x - 1 := by omega
      simp [run, step, turnOf, hpos, hdir, hc0, Dir.turnLeft, Dir.dx, Dir.dy, hs]
    cases hc1 : st.board (x - 1, Y)
    · -- If (x-1, Y) were white, entering W turns R to N, entering (x-1, Y+1)!
      exfalso
      rw [run_succ, h1] at hstay2
      simp [step, turnOf, Board.flip, ne01, hc1, Dir.turnRight, Dir.dx, Dir.dy] at hstay2
      omega
    · have h2 : run st 2 = { board := (st.board.flip (x, Y)).flip (x - 1, Y), pos := (x - 1, Y - 1), dir := .S } := by
        rw [run_succ, h1]
        have hs : Y + -1 = Y - 1 := by omega
        simp [step, turnOf, Board.flip, ne01, hc1, Dir.turnLeft, Dir.dx, Dir.dy, hs]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simp [h2]
      · simp [h2]
      · simp [h2, Board.flip, Ne.symm ne01, hc0]
      · simp [h2, Board.flip, ne01, hc1]

/-- **Bartosz Naskręcki's explicit 3-square witness for the `LL` erasure case on `y = 0`:**
    Starting from black squares `(0,-1), (1,-1), (2,-1)` with the ant at `(0,-1)` facing `E`,
    the ant stays in `y ≤ 0` for all first 11 steps (`L RR LL RR RR LL`), paints `(1,0)` and `(2,0)`
    black at steps 6–7, and erases both `(2,0)` and `(1,0)` back to white at steps 9–10 via `LL`! -/
def naskreckiInit : State :=
  { board := fun p => p = (0, -1) || p = (1, -1) || p = (2, -1)
    pos := (0, -1)
    dir := .E }

theorem naskrecki_LL_erasure_witness :
    (∀ k, k ≤ 11 → (run naskreckiInit k).pos.2 ≤ 0) ∧
    (run naskreckiInit 9).pos = (2, 0) ∧
    (run naskreckiInit 9).dir = .N ∧
    (run naskreckiInit 9).board (2, 0) = true ∧
    (run naskreckiInit 9).board (1, 0) = true ∧
    (run naskreckiInit 11).board (2, 0) = false ∧
    (run naskreckiInit 11).board (1, 0) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    match k with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide
    | 4 => decide | 5 => decide | 6 => decide | 7 => decide
    | 8 => decide | 9 => decide | 10 => decide | 11 => decide
    | k + 12 => omega
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- **Top-row leftmost endpoint persistence:**
    If `(x, Y)` is black and `(x - 1, Y)` is white, then entering `(x, Y)` heading `N`
    forces the ant into row `Y + 1` within 2 steps. -/
theorem top_row_leftmost_stays_black (st : State) (x Y : Int)
    (hpos : st.pos = (x, Y))
    (hdir : st.dir = .N)
    (hblk : st.board (x, Y) = true)
    (hwleft : st.board (x - 1, Y) = false) :
    (run st 2).pos.2 = Y + 1 := by
  have ne01 : (x - 1, Y) ≠ (x, Y) := by intro h; injection h with h1 _; omega
  have h1 : run st 1 = { board := st.board.flip (x, Y), pos := (x - 1, Y), dir := .W } := by
    have hs : x + -1 = x - 1 := by omega
    simp [run, step, turnOf, hpos, hdir, hblk, Dir.turnLeft, Dir.dx, Dir.dy, hs]
  rw [run_succ, h1]
  simp [step, turnOf, Board.flip, ne01, hwleft, Dir.turnRight, Dir.dx, Dir.dy]

/-- **Top-row rightmost endpoint persistence:**
    If `(x, Y)` is black, entering `(x, Y)` heading `E` immediately enters row `Y + 1` in 1 step. -/
theorem top_row_rightmost_stays_black (st : State) (x Y : Int)
    (hpos : st.pos = (x, Y))
    (hdir : st.dir = .E)
    (hblk : st.board (x, Y) = true) :
    (run st 1).pos.2 = Y + 1 := by
  simp [run, step, turnOf, hpos, hdir, hblk, Dir.turnLeft, Dir.dx, Dir.dy]

/-- **Theorem 3(b) (Right-column counterpart): `x = X` paint-or-erase domino dichotomy.**
    If the ant enters `(X, y)` heading `E` at state `st` and does not enter column `X + 1`
    within 2 steps (`(run st 2).pos.1 ≤ X`), then EITHER:
    - **Paint (`RR`)**: `(X, y)` and `(X, y - 1)` were white, both become black, and the ant
      exits at `(X - 1, y - 1)` heading `W` (with `(X + y + 1) % 2 = parity st`); OR
    - **Erase (`LL`)**: `(X, y)` and `(X, y + 1)` were black, both become white, and the ant
      exits at `(X - 1, y + 1)` heading `W`. -/
theorem right_col_excursion_dichotomy (st : State) (X y : Int)
    (hpos : st.pos = (X, y))
    (hdir : st.dir = .E)
    (hstay2 : (run st 2).pos.1 ≤ X) :
    (st.board (X, y) = false ∧
     st.board (X, y - 1) = false ∧
     (run st 2).pos = (X - 1, y - 1) ∧
     (run st 2).dir = .W ∧
     (run st 2).board (X, y) = true ∧
     (run st 2).board (X, y - 1) = true ∧
     (X + y + 1) % 2 = parity st)
    ∨
    (st.board (X, y) = true ∧
     st.board (X, y + 1) = true ∧
     (run st 2).pos = (X - 1, y + 1) ∧
     (run st 2).dir = .W ∧
     (run st 2).board (X, y) = false ∧
     (run st 2).board (X, y + 1) = false) := by
  cases hc0 : st.board (X, y)
  · left
    have ne01 : (X, y - 1) ≠ (X, y) := by intro h; injection h with _ h2; omega
    have h1 : run st 1 = { board := st.board.flip (X, y), pos := (X, y - 1), dir := .S } := by
      have hs : y + -1 = y - 1 := by omega
      simp [run, step, turnOf, hpos, hdir, hc0, Dir.turnRight, Dir.dx, Dir.dy, hs]
    cases hc1 : st.board (X, y - 1)
    · have h2 : run st 2 = { board := (st.board.flip (X, y)).flip (X, y - 1), pos := (X - 1, y - 1), dir := .W } := by
        rw [run_succ, h1]
        have hs : X + -1 = X - 1 := by omega
        simp [step, turnOf, Board.flip, ne01, hc1, Dir.turnRight, Dir.dx, Dir.dy, hs]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simp [h2]
      · simp [h2]
      · simp [h2, Board.flip, Ne.symm ne01, hc0]
      · simp [h2, Board.flip, ne01, hc1]
      · unfold parity; rw [hpos, hdir]; simp [Dir.toNat]
    · exfalso
      rw [run_succ, h1] at hstay2
      simp [step, turnOf, Board.flip, ne01, hc1, Dir.turnLeft, Dir.dx, Dir.dy] at hstay2
      omega
  · right
    have ne01 : (X, y + 1) ≠ (X, y) := by intro h; injection h with _ h2; omega
    have h1 : run st 1 = { board := st.board.flip (X, y), pos := (X, y + 1), dir := .N } := by
      simp [run, step, turnOf, hpos, hdir, hc0, Dir.turnLeft, Dir.dx, Dir.dy]
    cases hc1 : st.board (X, y + 1)
    · exfalso
      rw [run_succ, h1] at hstay2
      simp [step, turnOf, Board.flip, ne01, hc1, Dir.turnRight, Dir.dx, Dir.dy] at hstay2
      omega
    · have h2 : run st 2 = { board := (st.board.flip (X, y)).flip (X, y + 1), pos := (X - 1, y + 1), dir := .W } := by
        rw [run_succ, h1]
        have hs : X + -1 = X - 1 := by omega
        simp [step, turnOf, Board.flip, ne01, hc1, Dir.turnLeft, Dir.dx, Dir.dy, hs]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simp [h2]
      · simp [h2]
      · simp [h2, Board.flip, Ne.symm ne01, hc0]
      · simp [h2, Board.flip, ne01, hc1]

/-! ## 5. Theorem 3(c): Preparation Laws for Pieces `B` and `X_k` on Wall A -/

/-- **Theorem 3(c)(1a): Painting `(x0, t)` of piece `B` without entering row `t + 1`.**
    If `(x0, t)` has parity `(x0 + t + 1) % 2 = parity st` (required for a piece starting
    heading `E` at `(x0, t)`), is white at `st`, and the next step stays in `y ≤ t`,
    then `st.dir` MUST be `E` (turning `R` to `S`, NOT `W → R → N`). -/
theorem prepare_B_left_square (st : State) (x0 t : Int)
    (hpos : st.pos = (x0, t))
    (hpar : (x0 + t + 1) % 2 = parity st)
    (hwhite : st.board (x0, t) = false)
    (hstay : (step st).pos.2 ≤ t) :
    st.dir = .E ∧ (step st).dir = .S ∧ (step st).pos = (x0, t - 1) := by
  have hEW : st.dir = .E ∨ st.dir = .W := by
    unfold parity at hpar; rw [hpos] at hpar
    cases hd : st.dir <;> simp [hd, Dir.toNat] at hpar ⊢ <;> omega
  rcases hEW with hE | hW
  · refine ⟨hE, ?_, ?_⟩
    · simp [step, turnOf, hpos, hwhite, hE, Dir.turnRight]
    · have hs : t + -1 = t - 1 := by omega
      simp [step, turnOf, hpos, hwhite, hE, Dir.turnRight, Dir.dx, Dir.dy, hs]
  · exfalso
    simp [step, turnOf, hpos, hwhite, hW, Dir.turnRight, Dir.dx, Dir.dy] at hstay
    omega

/-- **Theorem 3(c)(1b): Painting `(x0 + 1, t)` of piece `B` without coming from row `t + 1`.**
    If `(x0 + 1, t)` has parity `(x0 + 1 + t) % 2 = parity s`, is reached at `k + 1` from
    `y ≤ t` (so not from `y = t + 1`), and is white, then entry MUST be heading `N`
    (turning `R` to `E`), so `(x0, t)` and `(x0 + 1, t)` cannot belong to the same horizontal domino! -/
theorem prepare_B_right_square (s : State) (x0 t : Int) (k : Nat)
    (hprev : (run s k).pos.2 ≤ t)
    (hcur : (run s (k + 1)).pos = (x0 + 1, t))
    (hpar : (x0 + 1 + t) % 2 = parity s)
    (hwhite : (run s (k + 1)).board (x0 + 1, t) = false) :
    (run s (k + 1)).dir = .N ∧ (run s (k + 2)).dir = .E ∧ (run s (k + 2)).pos = (x0 + 2, t) := by
  have hNS : (run s (k + 1)).dir = .N ∨ (run s (k + 1)).dir = .S := by
    have hp := parity_run s (k + 1)
    rw [← hpar] at hp
    unfold parity at hp; rw [hcur] at hp
    cases hd : (run s (k + 1)).dir <;> simp [hd, Dir.toNat] at hp ⊢ <;> omega
  have hN : (run s (k + 1)).dir = .N := by
    rcases hNS with hN | hS
    · exact hN
    · exfalso
      rw [run_succ] at hcur hS
      unfold step at hcur hS; dsimp only at hcur hS
      rw [hS] at hcur
      simp [Dir.dx, Dir.dy] at hcur
      have hy : (run s k).pos.2 + -1 = t := hcur.2
      omega
  refine ⟨hN, ?_, ?_⟩
  · rw [run_succ]; simp [step, turnOf, hcur, hwhite, hN, Dir.turnRight]
  · rw [run_succ]
    have hx : x0 + 1 + 1 = x0 + 2 := by omega
    simp [step, turnOf, hcur, hwhite, hN, Dir.turnRight, Dir.dx, Dir.dy, hx]

end CornerConditions.Theorem3

#print axioms CornerConditions.Theorem3.parity_run
#print axioms CornerConditions.Theorem3.outermost_first_visit_and_parity_lock
#print axioms CornerConditions.Theorem3.outermost_black_visit_breaks_through
#print axioms CornerConditions.Theorem3.forced_breakthrough_LRRRRL
#print axioms CornerConditions.Theorem3.forced_second_tip_RRRRL
#print axioms CornerConditions.Theorem3.top_row_excursion_dichotomy
#print axioms CornerConditions.Theorem3.naskrecki_LL_erasure_witness
#print axioms CornerConditions.Theorem3.top_row_leftmost_stays_black
#print axioms CornerConditions.Theorem3.top_row_rightmost_stays_black
#print axioms CornerConditions.Theorem3.right_col_excursion_dichotomy
#print axioms CornerConditions.Theorem3.prepare_B_left_square
#print axioms CornerConditions.Theorem3.prepare_B_right_square
