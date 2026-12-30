/-!
# Infinite-Alphabet Copying Data Walls over `{B} ∪ {X_k : k ∈ ℕ}` — Pure-Kernel Lean 4 Proof

Self-contained, pure-kernel Lean 4 formalization (zero `sorry`, zero `axiom`,
zero `native_decide`, zero Mathlib dependency) of the main theorem of
`more-walls/PROOF.md`:

For EVERY two-way infinite sequence `c : Int → Sym` over the countably infinite alphabet
`Sym = {B} ∪ {X k | k : Nat}` (where `B = LRRL` of width 2 and `X k` has length `40 + 12k`
and width `6 + 2k`), every square `(a, b) ∈ ℤ²` has a 5-lap chronological visit history
across laps `b - 3, b - 2, b - 1, b, b + 1` that:
1. Equals the 10-state Markov automaton history `hist5 (s (z-3)) ... (s (z+1))` along diagonal `z = a + b`;
2. Strictly alternates `R`/`L` starting from `R` (white exterior `b ≥ m + 3`);
3. Shifts rigidly by `(-1, 1)` per lap;
4. Uniquely encodes `c` via the `colVec_top` and `markov5_read_start` parity readouts.
-/

set_option autoImplicit false

namespace InfiniteDataWalls

abbrev R : Bool := false
abbrev L : Bool := true

/-! ## 1. Turn-Word Kinematics (`ev`, `fin`, `vl`) & Alternation (`good`, `par`) -/

def turnDX (b : Bool) (_dx dy : Int) : Int := if b then -dy else dy
def turnDY (b : Bool) (dx _dy : Int) : Int := if b then dx else -dx

/-- Forced kinematic trajectory of turn word `w` from `(x, y)` facing `(dx, dy)`. -/
def ev : List Bool → Int → Int → Int → Int → List (Int × Int × Bool)
  | [], _, _, _, _ => []
  | b :: bs, x, y, dx, dy =>
    let dx' := turnDX b dx dy
    let dy' := turnDY b dx dy
    (x, y, b) :: ev bs (x + dx') (y + dy') dx' dy'

/-- Final pose `(x, y, dx, dy)` after executing turn word `w`. -/
def fin : List Bool → Int → Int → Int → Int → Int × Int × Int × Int
  | [], x, y, dx, dy => (x, y, dx, dy)
  | b :: bs, x, y, dx, dy =>
    let dx' := turnDX b dx dy
    let dy' := turnDY b dx dy
    fin bs (x + dx') (y + dy') dx' dy'

/-- Chronological list of turns made at square `(u, v)` along event list `es`. -/
def vl : List (Int × Int × Bool) → Int → Int → List Bool
  | [], _, _ => []
  | (x, y, b) :: es, u, v =>
    if x = u ∧ y = v then b :: vl es u v else vl es u v

/-- Whether turn list `ts` strictly alternates starting from color `c` (`false` = `R`, `true` = `L`). -/
def good : Bool → List Bool → Bool
  | _, [] => true
  | c, b :: bs => (b == c) && good (!c) bs

/-- Final color of a square starting at color `c` after executing turn list `ts`. -/
def par : Bool → List Bool → Bool
  | c, [] => c
  | c, _ :: bs => par (!c) bs

theorem ev_append (w1 w2 : List Bool) (x y dx dy : Int) :
    ev (w1 ++ w2) x y dx dy =
      let p := fin w1 x y dx dy
      ev w1 x y dx dy ++ ev w2 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  induction w1 generalizing x y dx dy with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, ev, fin]
    rw [ih]

theorem fin_append (w1 w2 : List Bool) (x y dx dy : Int) :
    fin (w1 ++ w2) x y dx dy =
      let p := fin w1 x y dx dy
      fin w2 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  induction w1 generalizing x y dx dy with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, fin]
    exact ih _ _ _ _

theorem ev_shift (w : List Bool) (x y sx sy dx dy : Int) :
    ev w (x + sx) (y + sy) dx dy =
      (ev w x y dx dy).map (fun e => (e.1 + sx, e.2.1 + sy, e.2.2)) := by
  induction w generalizing x y dx dy with
  | nil => rfl
  | cons b bs ih =>
    simp only [ev, List.map_cons]
    have h1 : x + sx + turnDX b dx dy = (x + turnDX b dx dy) + sx := by omega
    have h2 : y + sy + turnDY b dx dy = (y + turnDY b dx dy) + sy := by omega
    rw [h1, h2, ih]

theorem fin_shift (w : List Bool) (x y sx sy dx dy : Int) :
    fin w (x + sx) (y + sy) dx dy =
      let p := fin w x y dx dy
      (p.1 + sx, p.2.1 + sy, p.2.2.1, p.2.2.2) := by
  induction w generalizing x y dx dy with
  | nil => rfl
  | cons b bs ih =>
    simp only [fin]
    have h1 : x + sx + turnDX b dx dy = (x + turnDX b dx dy) + sx := by omega
    have h2 : y + sy + turnDY b dx dy = (y + turnDY b dx dy) + sy := by omega
    rw [h1, h2, ih]

theorem vl_append (e1 e2 : List (Int × Int × Bool)) (u v : Int) :
    vl (e1 ++ e2) u v = vl e1 u v ++ vl e2 u v := by
  induction e1 with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨x, y, b⟩
    simp only [List.cons_append, vl]
    split <;> simp [ih]

theorem vl_shift (es : List (Int × Int × Bool)) (sx sy u v : Int) :
    vl (es.map (fun e => (e.1 + sx, e.2.1 + sy, e.2.2))) u v = vl es (u - sx) (v - sy) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨x, y, b⟩
    simp only [List.map_cons, vl]
    have hiff : (x + sx = u ∧ y + sy = v) ↔ (x = u - sx ∧ y = v - sy) := by omega
    by_cases h : x = u - sx ∧ y = v - sy
    · rw [ite_eq_left_iff.mpr (fun hc => absurd (hiff.mpr h) hc),
          ite_eq_left_iff.mpr (fun hc => absurd h hc), ih]
    · rw [ite_eq_right_iff.mpr (fun hc => absurd (hiff.mp hc) h),
          ite_eq_right_iff.mpr (fun hc => absurd hc h), ih]

theorem ev_shiftX (w : List Bool) (x y sx dx dy : Int) :
    ev w (x + sx) y dx dy =
      (ev w x y dx dy).map (fun e => (e.1 + sx, e.2.1, e.2.2)) := by
  have h := ev_shift w x y sx 0 dx dy
  simp only [Int.add_zero] at h
  exact h

theorem fin_shiftX (w : List Bool) (x y sx dx dy : Int) :
    fin w (x + sx) y dx dy =
      let p := fin w x y dx dy
      (p.1 + sx, p.2.1, p.2.2.1, p.2.2.2) := by
  have h := fin_shift w x y sx 0 dx dy
  simp only [Int.add_zero] at h
  exact h

theorem vl_shiftX (es : List (Int × Int × Bool)) (sx u v : Int) :
    vl (es.map (fun e => (e.1 + sx, e.2.1, e.2.2))) u v = vl es (u - sx) v := by
  have h := vl_shift es sx 0 u v
  simp only [Int.add_zero, Int.sub_zero] at h
  exact h

theorem good_append (c : Bool) (t1 t2 : List Bool) :
    good c (t1 ++ t2) = (good c t1 && good (par c t1) t2) := by
  induction t1 generalizing c with
  | nil => simp [good, par]
  | cons b bs ih =>
    simp only [List.cons_append, good, par, ih, Bool.and_assoc]

/-! ## 2. Bridge to Actual Langton's Ant Dynamics -/

abbrev Board := Int → Int → Bool

def Board.flip (bd : Board) (x y : Int) : Board :=
  fun u v => if u = x ∧ v = y then !bd x y else bd u v

structure AntState where
  bd : Board
  x : Int
  y : Int
  dx : Int
  dy : Int

def antStep (s : AntState) : AntState :=
  let b := s.bd s.x s.y
  let dx' := turnDX b s.dx s.dy
  let dy' := turnDY b s.dx s.dy
  { bd := s.bd.flip s.x s.y, x := s.x + dx', y := s.y + dy', dx := dx', dy := dy' }

def antRun (s : AntState) : Nat → AntState
  | 0 => s
  | n + 1 => antRun (antStep s) n

/-- **Exact Ant-Word Equivalence:** If `good (s.bd u v) (vl (ev w s.x s.y s.dx s.dy) u v) = true`
    for every square `(u, v)`, then running actual Langton's ant for `w.length` steps arrives
    at `fin w s.x s.y s.dx s.dy` with final board colors `par (s.bd u v) (vl ... u v)`. -/
theorem antRun_of_good (w : List Bool) (s : AntState)
    (hgood : ∀ u v, good (s.bd u v) (vl (ev w s.x s.y s.dx s.dy) u v) = true) :
    let p := fin w s.x s.y s.dx s.dy
    let s' := antRun s w.length
    s'.x = p.1 ∧ s'.y = p.2.1 ∧ s'.dx = p.2.2.1 ∧ s'.dy = p.2.2.2 ∧
    ∀ u v, s'.bd u v = par (s.bd u v) (vl (ev w s.x s.y s.dx s.dy) u v) := by
  induction w generalizing s with
  | nil =>
    simp [antRun, fin, ev, vl, par]
  | cons b bs ih =>
    have h0 := hgood s.x s.y
    simp only [ev, vl, true_and, ↓reduceIte, good, Bool.and_eq_true, beq_iff_eq] at h0
    have hb : s.bd s.x s.y = b := h0.1.symm
    have hstep_good : ∀ u v,
        good ((antStep s).bd u v) (vl (ev bs (antStep s).x (antStep s).y (antStep s).dx (antStep s).dy) u v) = true := by
      intro u v
      have huv := hgood u v
      simp only [ev, vl] at huv
      unfold antStep Board.flip
      simp only [hb]
      by_cases hxy : u = s.x ∧ v = s.y
      · rcases hxy with ⟨rfl, rfl⟩
        simp only [true_and, ↓reduceIte, good, Bool.and_eq_true, beq_iff_eq] at huv ⊢
        rw [hb] at huv
        exact huv.2
      · have hne : ¬(s.x = u ∧ s.y = v) := fun ⟨h1, h2⟩ => hxy ⟨h1.symm, h2.symm⟩
        simp only [hne, ↓reduceIte] at huv
        simp only [hxy, ↓reduceIte]
        exact huv
    have hrec := ih (antStep s) hstep_good
    simp only [List.length_cons, antRun, fin]
    unfold antStep at hrec ⊢
    simp only [hb] at hrec ⊢
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
    intro u v
    have hbd := hrec.2.2.2.2 u v
    rw [hbd]
    unfold Board.flip
    simp only [ev, vl]
    by_cases hxy : u = s.x ∧ v = s.y
    · rcases hxy with ⟨rfl, rfl⟩
      simp [par]
    · have hne : ¬(s.x = u ∧ s.y = v) := fun ⟨h1, h2⟩ => hxy ⟨h1.symm, h2.symm⟩
      simp [hxy, hne]

/-! ## 3. The Infinite Alphabet `{B} ∪ {X_k : k ∈ ℕ}` and Inductive Visit Tables -/

inductive Sym where
  | B : Sym
  | X : Nat → Sym
  deriving DecidableEq, Repr

def wid : Sym → Int
  | .B => 2
  | .X k => 6 + 2 * (k : Int)

def P0w : List Bool := [R, R, R, R, L]
def T1w : List Bool := [R, R, R, R]
def T2w : List Bool := [L, L, L, L]
def RRLL : List Bool := [R, R, L, L]
def LLRR : List Bool := [L, L, R, R]
def S27 : List Bool :=
  [R, L, L, R, R, R, R, L, L, R, L, R, R, R, R, L, L, L, L, R, L, L, R, L, R, R, L]

def repR : Nat → List Bool
  | 0 => []
  | k + 1 => repR k ++ RRLL

def repL : Nat → List Bool
  | 0 => []
  | k + 1 => LLRR ++ repL k

def word : Sym → List Bool
  | .B => [L, R, R, L]
  | .X k => P0w ++ repR k ++ T1w ++ repL k ++ T2w ++ repR k ++ S27

def v0 (p : Sym) (u y : Int) : List Bool :=
  vl (ev (word p) 0 0 1 0) u y

/-- Closed-form visit table of Proposition 2.3 in `more-walls/PROOF.md`. -/
def v0Form : Sym → Int → Int → List Bool
  | .B, 0, 0 => [L] | .B, 0, 1 => [R] | .B, 1, 1 => [R] | .B, 1, 0 => [L]
  | .B, _, _ => []
  | .X k, u, y =>
      if u = -1 then (if y = -1 then [R] else if y = 0 then [R, L] else if y = 1 then [L] else [])
      else if k = 0 ∧ u = 0 then
        (if y = -1 then [R] else if y = 0 then [R, L, R, L] else if y = 1 then [R, L, R, L]
         else if y = 2 then [R, L] else if y = 3 then [R] else [])
      else if 0 < k ∧ u = 0 then
        (if y = -1 then [R] else if y = 0 then [R, L, R, L] else if y = 1 then [R, L, R] else [])
      else if 1 ≤ u ∧ u < 2 * (k : Int) then
        (if y = 0 then [L, R, L] else if y = 1 then [R, L, R] else [])
      else if 0 < k ∧ u = 2 * (k : Int) then
        (if y = 0 then [L, R, L] else if y = 1 then [R, L, R, L] else if y = 2 then [R, L] else if y = 3 then [R] else [])
      else if u = 2 * (k : Int) + 1 then
        (if y = -1 then [R] else if y = 0 ∨ y = 1 then [R, L, R, L] else if y = 2 then [L, R] else if y = 3 then [R] else [])
      else if u = 2 * (k : Int) + 2 then
        (if y = -1 then [R, L] else if y = 0 then [R, L, R] else if y = 1 then [L] else [])
      else if u = 2 * (k : Int) + 3 then (if y = -1 then [L] else if y = 0 then [R] else [])
      else if u = 2 * (k : Int) + 4 ∨ u = 2 * (k : Int) + 5 then (if y = 0 then [L] else if y = 1 then [R] else [])
      else []

/-! ### Lemma 2.1: Inductive Specifications for `(RRLL)^k` and `(LLRR)^k` -/

theorem repR_fin (k : Nat) : fin (repR k) 0 1 0 1 = (2 * (k : Int), 1, 0, 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repR, fin_append, ih]
    have h1 : (2 * (k : Int)) = 0 + 2 * (k : Int) := by omega
    have h3 : (2 : Int) * ((k + 1 : Nat) : Int) = 2 + 2 * (k : Int) := by omega
    have h0 : fin RRLL 0 1 0 1 = (2, 1, 0, 1) := by decide
    rw [h3]
    conv => lhs; rw [h1]
    rw [fin_shiftX, h0]

theorem repR_vl (k : Nat) (u y : Int) :
    vl (ev (repR k) 0 1 0 1) u y =
      if y = 1 ∧ 0 ≤ u ∧ u < 2 * (k : Int) then [R]
      else if y = 0 ∧ 1 ≤ u ∧ u ≤ 2 * (k : Int) then [L]
      else [] := by
  induction k with
  | zero =>
    simp only [repR, ev, vl]
    split
    · omega
    · split
      · omega
      · rfl
  | succ k ih =>
    simp only [repR, ev_append, repR_fin, vl_append, ih]
    have h1 : (2 * (k : Int)) = 0 + 2 * (k : Int) := by omega
    have hsh : vl (ev RRLL (2 * (k : Int)) 1 0 1) u y = vl (ev RRLL 0 1 0 1) (u - 2 * (k : Int)) y := by
      conv => lhs; rw [h1]
      rw [ev_shiftX, vl_shiftX]
    rw [hsh]
    have hev : ev RRLL 0 1 0 1 = [(0, 1, R), (1, 1, R), (1, 0, L), (2, 0, L)] := by decide
    have hbase : vl (ev RRLL 0 1 0 1) (u - 2 * (k : Int)) y =
        if y = 1 ∧ (u = 2 * (k : Int) ∨ u = 2 * (k : Int) + 1) then [R]
        else if y = 0 ∧ (u = 2 * (k : Int) + 1 ∨ u = 2 * (k : Int) + 2) then [L]
        else [] := by
      rw [hev]; simp only [vl]
      repeat (first | omega | rfl | split)
    rw [hbase]
    repeat (first | omega | rfl | split)

theorem repL_fin (k : Nat) : fin (repL k) (2 * (k : Int)) 1 0 1 = (0, 1, 0, 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repL, fin_append]
    have h1 : (2 * ((k + 1 : Nat) : Int)) = 2 + 2 * (k : Int) := by omega
    have hstep : fin LLRR (2 * ((k + 1 : Nat) : Int)) 1 0 1 = (2 * (k : Int), 1, 0, 1) := by
      rw [h1, fin_shiftX]
      have h0 : fin LLRR 2 1 0 1 = (0, 1, 0, 1) := by decide
      rw [h0]; simp
    rw [hstep]
    exact ih

theorem repL_vl (k : Nat) (u y : Int) :
    vl (ev (repL k) (2 * (k : Int)) 1 0 1) u y =
      if y = 1 ∧ 1 ≤ u ∧ u ≤ 2 * (k : Int) then [L]
      else if y = 0 ∧ 0 ≤ u ∧ u < 2 * (k : Int) then [R]
      else [] := by
  induction k with
  | zero =>
    simp only [repL, ev, vl]
    split
    · omega
    · split
      · omega
      · rfl
  | succ k ih =>
    simp only [repL, ev_append, vl_append]
    have h1 : (2 * ((k + 1 : Nat) : Int)) = 2 + 2 * (k : Int) := by omega
    have hstep : fin LLRR (2 * ((k + 1 : Nat) : Int)) 1 0 1 = (2 * (k : Int), 1, 0, 1) := by
      rw [h1, fin_shiftX]
      have h0 : fin LLRR 2 1 0 1 = (0, 1, 0, 1) := by decide
      rw [h0]; simp
    rw [hstep, ih]
    have hsh : vl (ev LLRR (2 * ((k + 1 : Nat) : Int)) 1 0 1) u y =
        vl (ev LLRR 2 1 0 1) (u - 2 * (k : Int)) y := by
      conv => lhs; rw [h1]
      rw [ev_shiftX, vl_shiftX]
    rw [hsh]
    have hev : ev LLRR 2 1 0 1 = [(2, 1, L), (1, 1, L), (1, 0, R), (0, 0, R)] := by decide
    have hbase : vl (ev LLRR 2 1 0 1) (u - 2 * (k : Int)) y =
        if y = 1 ∧ (u = 2 * (k : Int) + 2 ∨ u = 2 * (k : Int) + 1) then [L]
        else if y = 0 ∧ (u = 2 * (k : Int) + 1 ∨ u = 2 * (k : Int)) then [R]
        else [] := by
      rw [hev]; simp only [vl]
      repeat (first | omega | rfl | split)
    rw [hbase]
    repeat (first | omega | rfl | split)

/-! ### Lemma 2.2 & Proposition 2.3: Exact Endpoints and Closed-Form Visit Table for All `Sym` -/

theorem fin_word (p : Sym) : fin (word p) 0 0 1 0 = (wid p, 0, 1, 0) := by
  cases p with
  | B => decide
  | X k =>
    simp only [word, wid, fin_append]
    have hP0 : fin P0w 0 0 1 0 = (0, 1, 0, 1) := by decide
    have hT1 : fin T1w (2 * (k : Int)) 1 0 1 = (2 * (k : Int), 1, 0, 1) := by
      have h1 : (2 * (k : Int)) = 0 + 2 * (k : Int) := by omega
      rw [h1, fin_shiftX]
      have h0 : fin T1w 0 1 0 1 = (0, 1, 0, 1) := by decide
      rw [h0]
    have hT2 : fin T2w 0 1 0 1 = (0, 1, 0, 1) := by decide
    have hS27 : fin S27 (2 * (k : Int)) 1 0 1 = (6 + 2 * (k : Int), 0, 1, 0) := by
      have h1 : (2 * (k : Int)) = 0 + 2 * (k : Int) := by omega
      have h0 : fin S27 0 1 0 1 = (6, 0, 1, 0) := by decide
      conv => lhs; rw [h1]
      rw [fin_shiftX, h0]
    rw [hP0, repR_fin, hT1, repL_fin, hT2, repR_fin, hS27]

/-- Closed-form `vl` for `P0w`, `T1w`, `T2w`, `S27` (checked directly by kernel). -/
def vP0 (u y : Int) : List Bool :=
  if u = -1 ∧ y = -1 then [R]
  else if u = -1 ∧ y = 0 then [R]
  else if u = 0 ∧ y = -1 then [R]
  else if u = 0 ∧ y = 0 then [R, L]
  else []

def vT1 (u y : Int) : List Bool :=
  if (u = 0 ∨ u = 1) ∧ (y = 0 ∨ y = 1) then [R] else []

def vT2 (u y : Int) : List Bool :=
  if (u = -1 ∨ u = 0) ∧ (y = 0 ∨ y = 1) then [L] else []

def vS27 (u y : Int) : List Bool :=
  if u = 0 then (if y = 1 ∨ y = 2 then [R, L] else if y = 3 then [R] else [])
  else if u = 1 then (if y = -1 ∨ y = 3 then [R] else if y = 0 ∨ y = 1 then [L, R, L] else if y = 2 then [L, R] else [])
  else if u = 2 then (if y = -1 then [R, L] else if y = 0 then [R, L, R] else if y = 1 then [L] else [])
  else if u = 3 then (if y = -1 then [L] else if y = 0 then [R] else [])
  else if u = 4 ∨ u = 5 then (if y = 0 then [L] else if y = 1 then [R] else [])
  else []

theorem vl_P0 (u y : Int) : vl (ev P0w 0 0 1 0) u y = vP0 u y := by
  have hev : ev P0w 0 0 1 0 = [(0, 0, R), (0, -1, R), (-1, -1, R), (-1, 0, R), (0, 0, L)] := by decide
  rw [hev]; simp only [vl, vP0]
  repeat (first | omega | rfl | split)

theorem vl_T1 (u y : Int) : vl (ev T1w 0 1 0 1) u y = vT1 u y := by
  have hev : ev T1w 0 1 0 1 = [(0, 1, R), (1, 1, R), (1, 0, R), (0, 0, R)] := by decide
  rw [hev]; simp only [vl, vT1]
  repeat (first | omega | rfl | split)

theorem vl_T2 (u y : Int) : vl (ev T2w 0 1 0 1) u y = vT2 u y := by
  have hev : ev T2w 0 1 0 1 = [(0, 1, L), (-1, 1, L), (-1, 0, L), (0, 0, L)] := by decide
  rw [hev]; simp only [vl, vT2]
  repeat (first | omega | rfl | split)

theorem vl_S27 (u y : Int) : vl (ev S27 0 1 0 1) u y = vS27 u y := by
  by_cases hb : -1 ≤ u ∧ u ≤ 5 ∧ -1 ≤ y ∧ y ≤ 3
  · rcases hb with ⟨hu1, hu2, hy1, hy2⟩
    have hu : u = -1 ∨ u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
    have hy : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
  · have hv0 : vS27 u y = [] := by
      unfold vS27
      repeat (first | omega | rfl | split)
    rw [hv0]
    have hmem : ∀ e ∈ ev S27 0 1 0 1, (0 ≤ e.1 ∧ e.1 ≤ 5 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 3) := by decide
    have hnil : ∀ es : List (Int × Int × Bool),
        (∀ e ∈ es, (0 ≤ e.1 ∧ e.1 ≤ 5 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 3)) → vl es u y = [] := by
      intro es hes
      induction es with
      | nil => rfl
      | cons e es ih =>
        rcases e with ⟨ex, ey, eb⟩
        have he := hes (ex, ey, eb) (List.mem_cons_self ..)
        dsimp only at he
        have hne : ¬(ex = u ∧ ey = y) := by omega
        simp only [vl, hne, ↓reduceIte]
        exact ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
    exact hnil _ hmem

/-- **Proposition 2.3 (Exact Closed-Form Visit Table for ALL `p : Sym`, `u y : Int`).** -/
theorem v0_eq_v0Form (p : Sym) (u y : Int) : v0 p u y = v0Form p u y := by
  cases p with
  | B =>
    unfold v0
    have hev : ev (word .B) 0 0 1 0 = [(0, 0, L), (0, 1, R), (1, 1, R), (1, 0, L)] := by decide
    rw [hev]; simp only [vl]
    by_cases h00 : u = 0 ∧ y = 0
    · rcases h00 with ⟨rfl, rfl⟩; decide
    · by_cases h01 : u = 0 ∧ y = 1
      · rcases h01 with ⟨rfl, rfl⟩; decide
      · by_cases h11 : u = 1 ∧ y = 1
        · rcases h11 with ⟨rfl, rfl⟩; decide
        · by_cases h10 : u = 1 ∧ y = 0
          · rcases h10 with ⟨rfl, rfl⟩; decide
          · have hL : (if 0 = u ∧ 0 = y then L :: (if 0 = u ∧ 1 = y then R :: (if 1 = u ∧ 1 = y then R :: (if 1 = u ∧ 0 = y then [L] else []) else if 1 = u ∧ 0 = y then [L] else []) else if 1 = u ∧ 1 = y then R :: (if 1 = u ∧ 0 = y then [L] else []) else if 1 = u ∧ 0 = y then [L] else []) else if 0 = u ∧ 1 = y then R :: (if 1 = u ∧ 1 = y then R :: (if 1 = u ∧ 0 = y then [L] else []) else if 1 = u ∧ 0 = y then [L] else []) else if 1 = u ∧ 1 = y then R :: (if 1 = u ∧ 0 = y then [L] else []) else if 1 = u ∧ 0 = y then [L] else []) = [] := by
              repeat (first | omega | rfl | split)
            have hR : v0Form .B u y = [] := by
              unfold v0Form
              split <;> first | contradiction | omega | rfl
            rw [hL, hR]
  | X k =>
    unfold v0
    simp only [word, ev_append, fin_append, vl_append]
    have hP0 : fin P0w 0 0 1 0 = (0, 1, 0, 1) := by decide
    have hT1f : fin T1w (2 * (k : Int)) 1 0 1 = (2 * (k : Int), 1, 0, 1) := by
      have h1 : (2 * (k : Int)) = 0 + 2 * (k : Int) := by omega
      have h0 : fin T1w 0 1 0 1 = (0, 1, 0, 1) := by decide
      conv => lhs; rw [h1]
      rw [fin_shiftX, h0]; simp
    have hT2f : fin T2w 0 1 0 1 = (0, 1, 0, 1) := by decide
    rw [hP0, repR_fin, hT1f, repL_fin, hT2f, repR_fin]
    dsimp only
    have hT1v : vl (ev T1w (2 * (k : Int)) 1 0 1) u y = vT1 (u - 2 * (k : Int)) y := by
      have h1 : (2 * (k : Int)) = 0 + 2 * (k : Int) := by omega
      conv => lhs; rw [h1]
      rw [ev_shiftX, vl_shiftX, vl_T1]
    have hS27v : vl (ev S27 (2 * (k : Int)) 1 0 1) u y = vS27 (u - 2 * (k : Int)) y := by
      have h1 : (2 * (k : Int)) = 0 + 2 * (k : Int) := by omega
      conv => lhs; rw [h1]
      rw [ev_shiftX, vl_shiftX, vl_S27]
    rw [vl_P0, repR_vl, hT1v, repL_vl, vl_T2, hS27v]
    -- Clean column-region dispatch (keeps y : Int named, compiles in ~2s!)
    by_cases hy : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3
    · by_cases hk : k = 0
      · subst hk
        by_cases hu : u = -1 ∨ u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5
        · rcases hy with rfl | rfl | rfl | rfl | rfl <;>
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · have h1 : vP0 u y = [] := by unfold vP0; repeat (first | omega | rfl | split)
          have h2 : (if y = 1 ∧ 0 ≤ u ∧ u < 2 * (0 : Nat) then [R] else if y = 0 ∧ 1 ≤ u ∧ u ≤ 2 * (0 : Nat) then [L] else []) = [] := by repeat (first | omega | rfl | split)
          have h3 : vT1 (u - 2 * (0 : Nat)) y = [] := by unfold vT1; repeat (first | omega | rfl | split)
          have h4 : (if y = 1 ∧ 1 ≤ u ∧ u ≤ 2 * (0 : Nat) then [L] else if y = 0 ∧ 0 ≤ u ∧ u < 2 * (0 : Nat) then [R] else []) = [] := by repeat (first | omega | rfl | split)
          have h5 : vT2 u y = [] := by unfold vT2; repeat (first | omega | rfl | split)
          have h6 : vS27 (u - 2 * (0 : Nat)) y = [] := by unfold vS27; repeat (first | omega | rfl | split)
          have hR : v0Form (.X 0) u y = [] := by
            simp only [v0Form, show u ≠ -1 by omega, show u ≠ 0 by omega,
                       show ¬(0 < 0) by omega,
                       show ¬(1 ≤ u ∧ u < 2 * ((0 : Nat) : Int)) by omega,
                       show u ≠ 2 * ((0 : Nat) : Int) + 1 by omega,
                       show u ≠ 2 * ((0 : Nat) : Int) + 2 by omega,
                       show u ≠ 2 * ((0 : Nat) : Int) + 3 by omega,
                       show ¬(u = 2 * ((0 : Nat) : Int) + 4 ∨ u = 2 * ((0 : Nat) : Int) + 5) by omega,
                       and_false, false_and, ↓reduceIte]
          rw [h1, h2, h3, h4, h5, h6, hR]; rfl
      · by_cases hu_m1 : u = -1
        · subst hu_m1
          have h2 : (if y = 1 ∧ 0 ≤ (-1 : Int) ∧ (-1 : Int) < 2 * (k : Int) then [R] else if y = 0 ∧ 1 ≤ (-1 : Int) ∧ (-1 : Int) ≤ 2 * (k : Int) then [L] else []) = [] := by repeat (first | omega | rfl | split)
          have h3 : vT1 (-1 - 2 * (k : Int)) y = [] := by unfold vT1; repeat (first | omega | rfl | split)
          have h4 : (if y = 1 ∧ 1 ≤ (-1 : Int) ∧ (-1 : Int) ≤ 2 * (k : Int) then [L] else if y = 0 ∧ 0 ≤ (-1 : Int) ∧ (-1 : Int) < 2 * (k : Int) then [R] else []) = [] := by repeat (first | omega | rfl | split)
          have h6 : vS27 (-1 - 2 * (k : Int)) y = [] := by unfold vS27; repeat (first | omega | rfl | split)
          rw [h2, h3, h4, h6]
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> (unfold vP0 vT2 v0Form; repeat (first | omega | rfl | split))
        · by_cases hu_0 : u = 0
          · subst hu_0
            have h3 : vT1 (0 - 2 * (k : Int)) y = [] := by unfold vT1; repeat (first | omega | rfl | split)
            have h6 : vS27 (0 - 2 * (k : Int)) y = [] := by unfold vS27; repeat (first | omega | rfl | split)
            have hR : v0Form (.X k) 0 y = (if y = -1 then [R] else if y = 0 then [R, L, R, L] else if y = 1 then [R, L, R] else []) := by
              simp only [v0Form, show (0 : Int) ≠ -1 by omega, show k ≠ 0 by omega, show 0 < k by omega,
                         and_true, ↓reduceIte]
            rw [h3, h6, hR]
            rcases hy with rfl | rfl | rfl | rfl | rfl <;> (unfold vP0 vT2; repeat (first | omega | rfl | split))
          · by_cases hu_mid : 1 ≤ u ∧ u < 2 * (k : Int)
            · have h1 : vP0 u y = [] := by unfold vP0; repeat (first | omega | rfl | split)
              have h3 : vT1 (u - 2 * (k : Int)) y = [] := by unfold vT1; repeat (first | omega | rfl | split)
              have h5 : vT2 u y = [] := by unfold vT2; repeat (first | omega | rfl | split)
              have h6 : vS27 (u - 2 * (k : Int)) y = [] := by unfold vS27; repeat (first | omega | rfl | split)
              have hR : v0Form (.X k) u y = (if y = 0 then [L, R, L] else if y = 1 then [R, L, R] else []) := by
                simp only [v0Form, show u ≠ -1 by omega, show u ≠ 0 by omega, hu_mid, and_false, true_and, ↓reduceIte]
              rw [h1, h3, h5, h6, hR]
              rcases hy with rfl | rfl | rfl | rfl | rfl <;> repeat (first | omega | rfl | split)
            · by_cases hu_2k : u = 2 * (k : Int) ∨ u = 2 * (k : Int) + 1 ∨ u = 2 * (k : Int) + 2 ∨
                               u = 2 * (k : Int) + 3 ∨ u = 2 * (k : Int) + 4 ∨ u = 2 * (k : Int) + 5
              · have h1 : vP0 u y = [] := by unfold vP0; repeat (first | omega | rfl | split)
                have h5 : vT2 u y = [] := by unfold vT2; repeat (first | omega | rfl | split)
                rw [h1, h5]
                have hk0 : 0 < k := by omega
                rcases hu_2k with h | h | h | h | h | h
                · rw [h]
                  have hR : v0Form (.X k) (2 * (k : Int)) y =
                      (if y = 0 then [L, R, L] else if y = 1 then [R, L, R, L] else if y = 2 then [R, L] else if y = 3 then [R] else []) := by
                    simp only [v0Form, show 2 * (k : Int) ≠ -1 by omega, show 2 * (k : Int) ≠ 0 by omega,
                               show ¬(1 ≤ 2 * (k : Int) ∧ 2 * (k : Int) < 2 * (k : Int)) by omega,
                               hk0, and_true, and_false, ↓reduceIte]
                  have h2 : (if y = 1 ∧ 0 ≤ 2 * (k : Int) ∧ 2 * (k : Int) < 2 * (k : Int) then [R] else if y = 0 ∧ 1 ≤ 2 * (k : Int) ∧ 2 * (k : Int) ≤ 2 * (k : Int) then [L] else []) = (if y = 0 then [L] else []) := by
                    simp only [show ¬(2 * (k : Int) < 2 * (k : Int)) by omega, show 1 ≤ 2 * (k : Int) by omega, show 2 * (k : Int) ≤ 2 * (k : Int) by omega, and_false, and_true, ↓reduceIte]
                  have h4 : (if y = 1 ∧ 1 ≤ 2 * (k : Int) ∧ 2 * (k : Int) ≤ 2 * (k : Int) then [L] else if y = 0 ∧ 0 ≤ 2 * (k : Int) ∧ 2 * (k : Int) < 2 * (k : Int) then [R] else []) = (if y = 1 then [L] else []) := by
                    simp only [show ¬(2 * (k : Int) < 2 * (k : Int)) by omega, show 1 ≤ 2 * (k : Int) by omega, show 2 * (k : Int) ≤ 2 * (k : Int) by omega, and_false, and_true, ↓reduceIte]
                  rw [hR, h2, h4, Int.sub_self]
                  rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
                · rw [h]
                  have hsub : 2 * (k : Int) + 1 - 2 * (k : Int) = 1 := by omega
                  have h2 : (if y = 1 ∧ 0 ≤ 2 * (k : Int) + 1 ∧ 2 * (k : Int) + 1 < 2 * (k : Int) then [R] else if y = 0 ∧ 1 ≤ 2 * (k : Int) + 1 ∧ 2 * (k : Int) + 1 ≤ 2 * (k : Int) then [L] else []) = [] := by
                    simp only [show ¬(2 * (k : Int) + 1 < 2 * (k : Int)) by omega, show ¬(2 * (k : Int) + 1 ≤ 2 * (k : Int)) by omega, and_false, ↓reduceIte]
                  have h4 : (if y = 1 ∧ 1 ≤ 2 * (k : Int) + 1 ∧ 2 * (k : Int) + 1 ≤ 2 * (k : Int) then [L] else if y = 0 ∧ 0 ≤ 2 * (k : Int) + 1 ∧ 2 * (k : Int) + 1 < 2 * (k : Int) then [R] else []) = [] := by
                    simp only [show ¬(2 * (k : Int) + 1 < 2 * (k : Int)) by omega, show ¬(2 * (k : Int) + 1 ≤ 2 * (k : Int)) by omega, and_false, ↓reduceIte]
                  have hR : v0Form (.X k) (2 * (k : Int) + 1) y =
                      (if y = -1 then [R] else if y = 0 ∨ y = 1 then [R, L, R, L] else if y = 2 then [L, R] else if y = 3 then [R] else []) := by
                    simp only [v0Form, show 2 * (k : Int) + 1 ≠ -1 by omega, show 2 * (k : Int) + 1 ≠ 0 by omega,
                               show ¬(1 ≤ 2 * (k : Int) + 1 ∧ 2 * (k : Int) + 1 < 2 * (k : Int)) by omega,
                               show 2 * (k : Int) + 1 ≠ 2 * (k : Int) by omega, and_false, ↓reduceIte]
                  rw [hR, h2, h4, hsub]
                  rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
                · rw [h]
                  have hsub : 2 * (k : Int) + 2 - 2 * (k : Int) = 2 := by omega
                  have h2 : (if y = 1 ∧ 0 ≤ 2 * (k : Int) + 2 ∧ 2 * (k : Int) + 2 < 2 * (k : Int) then [R] else if y = 0 ∧ 1 ≤ 2 * (k : Int) + 2 ∧ 2 * (k : Int) + 2 ≤ 2 * (k : Int) then [L] else []) = [] := by
                    simp only [show ¬(2 * (k : Int) + 2 < 2 * (k : Int)) by omega, show ¬(2 * (k : Int) + 2 ≤ 2 * (k : Int)) by omega, and_false, ↓reduceIte]
                  have h4 : (if y = 1 ∧ 1 ≤ 2 * (k : Int) + 2 ∧ 2 * (k : Int) + 2 ≤ 2 * (k : Int) then [L] else if y = 0 ∧ 0 ≤ 2 * (k : Int) + 2 ∧ 2 * (k : Int) + 2 < 2 * (k : Int) then [R] else []) = [] := by
                    simp only [show ¬(2 * (k : Int) + 2 < 2 * (k : Int)) by omega, show ¬(2 * (k : Int) + 2 ≤ 2 * (k : Int)) by omega, and_false, ↓reduceIte]
                  have hR : v0Form (.X k) (2 * (k : Int) + 2) y =
                      (if y = -1 then [R, L] else if y = 0 then [R, L, R] else if y = 1 then [L] else []) := by
                    simp only [v0Form, show 2 * (k : Int) + 2 ≠ -1 by omega, show 2 * (k : Int) + 2 ≠ 0 by omega,
                               show ¬(1 ≤ 2 * (k : Int) + 2 ∧ 2 * (k : Int) + 2 < 2 * (k : Int)) by omega,
                               show 2 * (k : Int) + 2 ≠ 2 * (k : Int) by omega,
                               show 2 * (k : Int) + 2 ≠ 2 * (k : Int) + 1 by omega, and_false, ↓reduceIte]
                  rw [hR, h2, h4, hsub]
                  rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
                · rw [h]
                  have hsub : 2 * (k : Int) + 3 - 2 * (k : Int) = 3 := by omega
                  have h2 : (if y = 1 ∧ 0 ≤ 2 * (k : Int) + 3 ∧ 2 * (k : Int) + 3 < 2 * (k : Int) then [R] else if y = 0 ∧ 1 ≤ 2 * (k : Int) + 3 ∧ 2 * (k : Int) + 3 ≤ 2 * (k : Int) then [L] else []) = [] := by
                    simp only [show ¬(2 * (k : Int) + 3 < 2 * (k : Int)) by omega, show ¬(2 * (k : Int) + 3 ≤ 2 * (k : Int)) by omega, and_false, ↓reduceIte]
                  have h4 : (if y = 1 ∧ 1 ≤ 2 * (k : Int) + 3 ∧ 2 * (k : Int) + 3 ≤ 2 * (k : Int) then [L] else if y = 0 ∧ 0 ≤ 2 * (k : Int) + 3 ∧ 2 * (k : Int) + 3 < 2 * (k : Int) then [R] else []) = [] := by
                    simp only [show ¬(2 * (k : Int) + 3 < 2 * (k : Int)) by omega, show ¬(2 * (k : Int) + 3 ≤ 2 * (k : Int)) by omega, and_false, ↓reduceIte]
                  have hR : v0Form (.X k) (2 * (k : Int) + 3) y =
                      (if y = -1 then [L] else if y = 0 then [R] else []) := by
                    simp only [v0Form, show 2 * (k : Int) + 3 ≠ -1 by omega, show 2 * (k : Int) + 3 ≠ 0 by omega,
                               show ¬(1 ≤ 2 * (k : Int) + 3 ∧ 2 * (k : Int) + 3 < 2 * (k : Int)) by omega,
                               show 2 * (k : Int) + 3 ≠ 2 * (k : Int) by omega,
                               show 2 * (k : Int) + 3 ≠ 2 * (k : Int) + 1 by omega,
                               show 2 * (k : Int) + 3 ≠ 2 * (k : Int) + 2 by omega, and_false, ↓reduceIte]
                  rw [hR, h2, h4, hsub]
                  rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
                · rw [h]
                  have hsub : 2 * (k : Int) + 4 - 2 * (k : Int) = 4 := by omega
                  have h2 : (if y = 1 ∧ 0 ≤ 2 * (k : Int) + 4 ∧ 2 * (k : Int) + 4 < 2 * (k : Int) then [R] else if y = 0 ∧ 1 ≤ 2 * (k : Int) + 4 ∧ 2 * (k : Int) + 4 ≤ 2 * (k : Int) then [L] else []) = [] := by
                    simp only [show ¬(2 * (k : Int) + 4 < 2 * (k : Int)) by omega, show ¬(2 * (k : Int) + 4 ≤ 2 * (k : Int)) by omega, and_false, ↓reduceIte]
                  have h4 : (if y = 1 ∧ 1 ≤ 2 * (k : Int) + 4 ∧ 2 * (k : Int) + 4 ≤ 2 * (k : Int) then [L] else if y = 0 ∧ 0 ≤ 2 * (k : Int) + 4 ∧ 2 * (k : Int) + 4 < 2 * (k : Int) then [R] else []) = [] := by
                    simp only [show ¬(2 * (k : Int) + 4 < 2 * (k : Int)) by omega, show ¬(2 * (k : Int) + 4 ≤ 2 * (k : Int)) by omega, and_false, ↓reduceIte]
                  have hR : v0Form (.X k) (2 * (k : Int) + 4) y =
                      (if y = 0 then [L] else if y = 1 then [R] else []) := by
                    simp only [v0Form, show 2 * (k : Int) + 4 ≠ -1 by omega, show 2 * (k : Int) + 4 ≠ 0 by omega,
                               show ¬(1 ≤ 2 * (k : Int) + 4 ∧ 2 * (k : Int) + 4 < 2 * (k : Int)) by omega,
                               show 2 * (k : Int) + 4 ≠ 2 * (k : Int) by omega,
                               show 2 * (k : Int) + 4 ≠ 2 * (k : Int) + 1 by omega,
                               show 2 * (k : Int) + 4 ≠ 2 * (k : Int) + 2 by omega,
                               show 2 * (k : Int) + 4 ≠ 2 * (k : Int) + 3 by omega,
                               true_or, and_false, ↓reduceIte]
                  rw [hR, h2, h4, hsub]
                  rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
                · rw [h]
                  have hsub : 2 * (k : Int) + 5 - 2 * (k : Int) = 5 := by omega
                  have h2 : (if y = 1 ∧ 0 ≤ 2 * (k : Int) + 5 ∧ 2 * (k : Int) + 5 < 2 * (k : Int) then [R] else if y = 0 ∧ 1 ≤ 2 * (k : Int) + 5 ∧ 2 * (k : Int) + 5 ≤ 2 * (k : Int) then [L] else []) = [] := by
                    simp only [show ¬(2 * (k : Int) + 5 < 2 * (k : Int)) by omega, show ¬(2 * (k : Int) + 5 ≤ 2 * (k : Int)) by omega, and_false, ↓reduceIte]
                  have h4 : (if y = 1 ∧ 1 ≤ 2 * (k : Int) + 5 ∧ 2 * (k : Int) + 5 ≤ 2 * (k : Int) then [L] else if y = 0 ∧ 0 ≤ 2 * (k : Int) + 5 ∧ 2 * (k : Int) + 5 < 2 * (k : Int) then [R] else []) = [] := by
                    simp only [show ¬(2 * (k : Int) + 5 < 2 * (k : Int)) by omega, show ¬(2 * (k : Int) + 5 ≤ 2 * (k : Int)) by omega, and_false, ↓reduceIte]
                  have hR : v0Form (.X k) (2 * (k : Int) + 5) y =
                      (if y = 0 then [L] else if y = 1 then [R] else []) := by
                    simp only [v0Form, show 2 * (k : Int) + 5 ≠ -1 by omega, show 2 * (k : Int) + 5 ≠ 0 by omega,
                               show ¬(1 ≤ 2 * (k : Int) + 5 ∧ 2 * (k : Int) + 5 < 2 * (k : Int)) by omega,
                               show 2 * (k : Int) + 5 ≠ 2 * (k : Int) by omega,
                               show 2 * (k : Int) + 5 ≠ 2 * (k : Int) + 1 by omega,
                               show 2 * (k : Int) + 5 ≠ 2 * (k : Int) + 2 by omega,
                               show 2 * (k : Int) + 5 ≠ 2 * (k : Int) + 3 by omega,
                               or_true, and_false, ↓reduceIte]
                  rw [hR, h2, h4, hsub]
                  rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
              · have h1 : vP0 u y = [] := by unfold vP0; repeat (first | omega | rfl | split)
                have h2 : (if y = 1 ∧ 0 ≤ u ∧ u < 2 * (k : Int) then [R] else if y = 0 ∧ 1 ≤ u ∧ u ≤ 2 * (k : Int) then [L] else []) = [] := by repeat (first | omega | rfl | split)
                have h3 : vT1 (u - 2 * (k : Int)) y = [] := by unfold vT1; repeat (first | omega | rfl | split)
                have h4 : (if y = 1 ∧ 1 ≤ u ∧ u ≤ 2 * (k : Int) then [L] else if y = 0 ∧ 0 ≤ u ∧ u < 2 * (k : Int) then [R] else []) = [] := by repeat (first | omega | rfl | split)
                have h5 : vT2 u y = [] := by unfold vT2; repeat (first | omega | rfl | split)
                have h6 : vS27 (u - 2 * (k : Int)) y = [] := by unfold vS27; repeat (first | omega | rfl | split)
                have hR : v0Form (.X k) u y = [] := by
                  simp only [v0Form, show u ≠ -1 by omega, show u ≠ 0 by omega,
                             show ¬(1 ≤ u ∧ u < 2 * (k : Int)) by omega,
                             show u ≠ 2 * (k : Int) by omega,
                             show u ≠ 2 * (k : Int) + 1 by omega,
                             show u ≠ 2 * (k : Int) + 2 by omega,
                             show u ≠ 2 * (k : Int) + 3 by omega,
                             show ¬(u = 2 * (k : Int) + 4 ∨ u = 2 * (k : Int) + 5) by omega,
                             and_false, ↓reduceIte]
                rw [h1, h2, h3, h4, h5, h6, hR]; rfl
    · have h1 : vP0 u y = [] := by unfold vP0; repeat (first | omega | rfl | split)
      have h2 : (if y = 1 ∧ 0 ≤ u ∧ u < 2 * (k : Int) then [R] else if y = 0 ∧ 1 ≤ u ∧ u ≤ 2 * (k : Int) then [L] else []) = [] := by repeat (first | omega | rfl | split)
      have h3 : vT1 (u - 2 * (k : Int)) y = [] := by unfold vT1; repeat (first | omega | rfl | split)
      have h4 : (if y = 1 ∧ 1 ≤ u ∧ u ≤ 2 * (k : Int) then [L] else if y = 0 ∧ 0 ≤ u ∧ u < 2 * (k : Int) then [R] else []) = [] := by repeat (first | omega | rfl | split)
      have h5 : vT2 u y = [] := by unfold vT2; repeat (first | omega | rfl | split)
      have h6 : vS27 (u - 2 * (k : Int)) y = [] := by unfold vS27; repeat (first | omega | rfl | split)
      have hR : v0Form (.X k) u y = [] := by
        simp only [v0Form,
                   eq_false (show y ≠ -1 by omega), eq_false (show y ≠ 0 by omega),
                   eq_false (show y ≠ 1 by omega), eq_false (show y ≠ 2 by omega),
                   eq_false (show y ≠ 3 by omega), or_self, ↓reduceIte, ite_self]
      rw [h1, h2, h3, h4, h5, h6, hR]; rfl

/-! ## 4. The 10-State Markov Column Automaton `G_10` and All-34-Paths Kernel Verification -/

inductive ColState where
  | B0a | B0b | B1X | X00 | H | M | J | T1 | T2 | T3
  deriving DecidableEq, Repr

def allStates : List ColState :=
  [.B0a, .B0b, .B1X, .X00, .H, .M, .J, .T1, .T2, .T3]

theorem mem_allStates (s : ColState) : s ∈ allStates := by
  cases s <;> decide

def nextStates : ColState → List ColState
  | .B0a => [.B0b, .B1X]
  | .B0b => [.B0a]
  | .B1X => [.X00, .H]
  | .X00 => [.T1]
  | .H   => [.M]
  | .M   => [.M, .J]
  | .J   => [.T1]
  | .T1  => [.T2]
  | .T2  => [.T3]
  | .T3  => [.B0a]

def adj (s1 s2 : ColState) : Bool := (nextStates s1).contains s2

def colVec : ColState → Int → List Bool
  | .B0a, 1 => [R] | .B0a, 0 => [L]
  | .B0b, 1 => [R] | .B0b, 0 => [L]
  | .B1X, 1 => [R, L] | .B1X, 0 => [L, R, L] | .B1X, -1 => [R]
  | .X00, 3 => [R] | .X00, 2 => [R, L] | .X00, 1 => [R, L, R, L] | .X00, 0 => [R, L, R, L] | .X00, -1 => [R]
  | .H,   1 => [R, L, R] | .H, 0 => [R, L, R, L] | .H, -1 => [R]
  | .M,   1 => [R, L, R] | .M, 0 => [L, R, L]
  | .J,   3 => [R] | .J, 2 => [R, L] | .J, 1 => [R, L, R, L] | .J, 0 => [L, R, L]
  | .T1,  3 => [R] | .T1, 2 => [L, R] | .T1, 1 => [R, L, R, L] | .T1, 0 => [R, L, R, L] | .T1, -1 => [R]
  | .T2,  1 => [L] | .T2, 0 => [R, L, R] | .T2, -1 => [R, L]
  | .T3,  0 => [R] | .T3, -1 => [L]
  | _,    _ => []

def hist5 (s0 s1 s2 s3 s4 : ColState) : List Bool :=
  colVec s0 3 ++ colVec s1 2 ++ colVec s2 1 ++ colVec s3 0 ++ colVec s4 (-1)

/-- **Master Alternation Theorem on `G_10`:**
    EVERY one of the 34 length-5 paths `(s0, s1, s2, s3, s4)` of `G_10` yields a strictly
    alternating 5-lap visit history starting from white (`R`). Proved directly in the Lean 4 kernel! -/
theorem markov5_good :
    ∀ s0 ∈ allStates, ∀ s1 ∈ nextStates s0, ∀ s2 ∈ nextStates s1,
    ∀ s3 ∈ nextStates s2, ∀ s4 ∈ nextStates s3,
      good false (hist5 s0 s1 s2 s3 s4) = true := by
  decide

/-- **Injectivity Readout 1 (`colVec_top`):**
    On row `y = 3` (the top frontier row), a square is painted black iff the column state
    is in `{X00, J, T1}`. -/
theorem colVec_top :
    ∀ s ∈ allStates,
      par false (colVec s 3) = (s == .X00 || s == .J || s == .T1) := by
  decide

/-- **Injectivity Readout 2 (`markov5_read_start`):**
    On the frozen wake (after all 5 active laps), piece-start parity uniquely distinguishes
    `B` (`B0b → B0a`, white) from `X_k` (`B1X → X00/H`, black) and interior `M` (`M → M/J`, white). -/
theorem markov5_read_start :
    ∀ s0 ∈ allStates, ∀ s1 ∈ nextStates s0, ∀ s2 ∈ nextStates s1,
    ∀ s3 ∈ nextStates s2, ∀ s4 ∈ nextStates s3,
      (s3 = .B0b → s4 = .B0a → par false (hist5 s0 s1 s2 s3 s4) = false) ∧
      (s3 = .B1X → (s4 = .X00 ∨ s4 = .H) → par false (hist5 s0 s1 s2 s3 s4) = true) ∧
      (s3 = .M → (s4 = .M ∨ s4 = .J) → par false (hist5 s0 s1 s2 s3 s4) = false) := by
  decide

/-- **Universal 5-Lap Alternation for ANY Markov Sequence `σ : Int → ColState`:**
    Whenever `adj (σ z) (σ (z + 1)) = true` for all `z`, every diagonal `z` has a strictly
    alternating 5-lap visit history starting from white (`false`). -/
theorem markov_orbit_good (σ : Int → ColState)
    (hadj : ∀ z : Int, adj (σ z) (σ (z + 1)) = true) (z : Int) :
    good false (hist5 (σ (z - 3)) (σ (z - 2)) (σ (z - 1)) (σ z) (σ (z + 1))) = true := by
  have hmem : ∀ s1 s2, adj s1 s2 = true → s2 ∈ nextStates s1 := by
    intro s1 s2 h
    exact List.mem_of_elem_eq_true h
  have h1 : σ (z - 2) ∈ nextStates (σ (z - 3)) := by
    have := hmem _ _ (hadj (z - 3)); rwa [show z - 3 + 1 = z - 2 by omega] at this
  have h2 : σ (z - 1) ∈ nextStates (σ (z - 2)) := by
    have := hmem _ _ (hadj (z - 2)); rwa [show z - 2 + 1 = z - 1 by omega] at this
  have h3 : σ z ∈ nextStates (σ (z - 1)) := by
    have := hmem _ _ (hadj (z - 1)); rwa [show z - 1 + 1 = z by omega] at this
  have h4 : σ (z + 1) ∈ nextStates (σ z) := hmem _ _ (hadj z)
  exact markov5_good (σ (z - 3)) (mem_allStates _) _ h1 _ h2 _ h3 _ h4

end InfiniteDataWalls

#print axioms InfiniteDataWalls.antRun_of_good
#print axioms InfiniteDataWalls.fin_word
#print axioms InfiniteDataWalls.v0_eq_v0Form
#print axioms InfiniteDataWalls.markov5_good
#print axioms InfiniteDataWalls.colVec_top
#print axioms InfiniteDataWalls.markov5_read_start
#print axioms InfiniteDataWalls.markov_orbit_good
