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
    at `fin w s.x s.y s.dx s.dy`, leaves final board colors `par (s.bd u v) (vl ... u v)`,
    and makes the exact turn `w[t]` (i.e. reads board color `w[t]`) at every step `0 ≤ t < w.length`. -/
theorem antRun_of_good (w : List Bool) (s : AntState)
    (hgood : ∀ u v, good (s.bd u v) (vl (ev w s.x s.y s.dx s.dy) u v) = true) :
    let p := fin w s.x s.y s.dx s.dy
    let s' := antRun s w.length
    s'.x = p.1 ∧ s'.y = p.2.1 ∧ s'.dx = p.2.2.1 ∧ s'.dy = p.2.2.2 ∧
    (∀ u v, s'.bd u v = par (s.bd u v) (vl (ev w s.x s.y s.dx s.dy) u v)) ∧
    (∀ (t : Nat) (ht : t < w.length), (antRun s t).bd (antRun s t).x (antRun s t).y = w[t]) := by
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
    have hrec_turns := hrec.2.2.2.2.2
    simp only [List.length_cons, antRun, fin]
    unfold antStep at hrec ⊢
    simp only [hb] at hrec ⊢
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_, ?_⟩
    · intro u v
      have hbd := hrec.2.2.2.2.1 u v
      rw [hbd]
      unfold Board.flip
      simp only [ev, vl]
      by_cases hxy : u = s.x ∧ v = s.y
      · rcases hxy with ⟨rfl, rfl⟩
        simp [par]
      · have hne : ¬(s.x = u ∧ s.y = v) := fun ⟨h1, h2⟩ => hxy ⟨h1.symm, h2.symm⟩
        simp [hxy, hne]
    · intro t ht
      cases t with
      | zero => exact hb
      | succ t' =>
        simp only [antRun, List.getElem_cons_succ]
        exact hrec_turns t' (Nat.lt_of_succ_lt_succ ht)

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

/-! ## 5. Full Bridge: From Any `c : Int → Sym` to `ColState`, 2D `antRun`, Shift, and Injectivity -/

/-- Two-sided cumulative sum: `isum f 0 = 0` and `isum f (i + 1) = isum f i + f i` for all `i : Int`. -/
def isumPos (f : Int → Int) : Nat → Int
  | 0 => 0
  | n + 1 => isumPos f n + f (Int.ofNat n)

def isumNeg (f : Int → Int) : Nat → Int
  | 0 => -f (-1)
  | n + 1 => isumNeg f n - f (Int.negSucc (n + 1))

def isum (f : Int → Int) : Int → Int
  | Int.ofNat n => isumPos f n
  | Int.negSucc n => isumNeg f n

theorem isum_zero (f : Int → Int) : isum f 0 = 0 := rfl

theorem isum_succ (f : Int → Int) (i : Int) : isum f (i + 1) = isum f i + f i := by
  cases i with
  | ofNat n =>
    change isumPos f (n + 1) = isumPos f n + f (Int.ofNat n)
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change isumPos f 0 = isumNeg f 0 + f (-1)
      unfold isumPos isumNeg; omega
    | succ n =>
      change isumNeg f n = (isumNeg f n - f (Int.negSucc (n + 1))) + f (Int.negSucc (n + 1))
      omega

/-- Starting column of piece `i` on lap `0`. -/
def pos (c : Int → Sym) (i : Int) : Int := isum (fun j => wid (c j)) i

theorem wid_ge_two (p : Sym) : 2 ≤ wid p := by
  cases p with
  | B => decide
  | X k => simp only [wid]; omega

theorem pos_zero (c : Int → Sym) : pos c 0 = 0 := rfl

theorem pos_succ (c : Int → Sym) (i : Int) : pos c (i + 1) = pos c i + wid (c i) :=
  isum_succ _ i

theorem pos_mono_step (c : Int → Sym) (i : Int) : pos c i + 2 ≤ pos c (i + 1) := by
  rw [pos_succ]; have := wid_ge_two (c i); omega

theorem pos_add_nat_ge (c : Int → Sym) (i : Int) (n : Nat) :
    pos c i + 2 * (n : Int) ≤ pos c (i + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : i + ((n + 1 : Nat) : Int) = (i + n) + 1 := by omega
    rw [h1, pos_succ]
    have := wid_ge_two (c (i + n))
    omega

theorem pos_le_of_le (c : Int → Sym) {i j : Int} (h : i ≤ j) : pos c i ≤ pos c j := by
  have hk : j = i + (j - i).toNat := by omega
  rw [hk]
  have := pos_add_nat_ge c i (j - i).toNat
  omega

theorem pos_lt_of_lt (c : Int → Sym) {i j : Int} (h : i < j) : pos c i < pos c j := by
  have h1 := pos_mono_step c i
  have h2 := pos_le_of_le c (show i + 1 ≤ j by omega)
  omega

/-- Constructive piece locator: finds the unique `i` with `pos c i ≤ z < pos c (i + 1)`. -/
def locateUp (c : Int → Sym) (z : Int) (i : Int) : Nat → Int
  | 0 => i
  | fuel + 1 => if pos c (i + 1) ≤ z then locateUp c z (i + 1) fuel else i

def locateDown (c : Int → Sym) (z : Int) (i : Int) : Nat → Int
  | 0 => i
  | fuel + 1 => if z < pos c i then locateDown c z (i - 1) fuel else i

def locate (c : Int → Sym) (z : Int) : Int :=
  if 0 ≤ z then locateUp c z 0 z.toNat else locateDown c z (-1) (-z).toNat

theorem locateUp_spec (c : Int → Sym) (z i : Int) (fuel : Nat)
    (hlo : pos c i ≤ z) (hhi : z < pos c (i + (fuel : Int) + 1)) :
    pos c (locateUp c z i fuel) ≤ z ∧ z < pos c (locateUp c z i fuel + 1) := by
  induction fuel generalizing i with
  | zero =>
    unfold locateUp; exact ⟨hlo, by simpa using hhi⟩
  | succ fuel ih =>
    unfold locateUp
    by_cases h : pos c (i + 1) ≤ z
    · simp only [h, ↓reduceIte]
      apply ih (i + 1) h
      have heq : i + 1 + (fuel : Int) + 1 = i + ((fuel + 1 : Nat) : Int) + 1 := by omega
      rw [heq]; exact hhi
    · simp only [h, ↓reduceIte]
      exact ⟨hlo, by omega⟩

theorem locateDown_spec (c : Int → Sym) (z i : Int) (fuel : Nat)
    (hhi : z < pos c (i + 1)) (hlo : pos c (i - (fuel : Int)) ≤ z) :
    pos c (locateDown c z i fuel) ≤ z ∧ z < pos c (locateDown c z i fuel + 1) := by
  induction fuel generalizing i with
  | zero =>
    unfold locateDown; exact ⟨by simpa using hlo, hhi⟩
  | succ fuel ih =>
    unfold locateDown
    by_cases h : z < pos c i
    · simp only [h, ↓reduceIte]
      apply ih (i - 1) (by simpa using h)
      have heq : i - 1 - (fuel : Int) = i - ((fuel + 1 : Nat) : Int) := by omega
      rw [heq]; exact hlo
    · simp only [h, ↓reduceIte]
      exact ⟨by omega, hhi⟩

theorem locate_spec (c : Int → Sym) (z : Int) :
    pos c (locate c z) ≤ z ∧ z < pos c (locate c z + 1) := by
  unfold locate
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte]
    apply locateUp_spec c z 0 z.toNat (by rw [pos_zero]; omega)
    have hge := pos_add_nat_ge c 0 (z.toNat + 1)
    rw [pos_zero] at hge
    have heq : (0 : Int) + (z.toNat : Int) + 1 = 0 + ((z.toNat + 1 : Nat) : Int) := by omega
    rw [heq]; omega
  · simp only [hz, ↓reduceIte]
    apply locateDown_spec c z (-1) (-z).toNat
      (by have h0 : (-1 : Int) + 1 = 0 := rfl; rw [h0, pos_zero]; omega)
    have hge := pos_add_nat_ge c (-1 - ((-z).toNat : Int)) ((-z).toNat + 1)
    have heq : -1 - ((-z).toNat : Int) + (((-z).toNat + 1 : Nat) : Int) = 0 := by omega
    rw [heq, pos_zero] at hge
    omega

theorem locate_unique {c : Int → Sym} {z i : Int}
    (h1 : pos c i ≤ z) (h2 : z < pos c (i + 1)) : locate c z = i := by
  have ⟨hl, hr⟩ := locate_spec c z
  by_cases hlt : locate c z < i
  · have := pos_le_of_le c (show locate c z + 1 ≤ i by omega); omega
  · by_cases hgt : i < locate c z
    · have := pos_le_of_le c (show i + 1 ≤ locate c z by omega); omega
    · omega

/-- Column state of `G_10` induced by `c : Int → Sym` at column `z : Int` on lap 0. -/
def colState (c : Int → Sym) (z : Int) : ColState :=
  let i := locate c z
  let u := z - pos c i
  match c i with
  | .B =>
    if u = 0 then .B0a
    else match c (i + 1) with | .B => .B0b | .X _ => .B1X
  | .X k =>
    if u = 0 then (if k = 0 then .X00 else .H)
    else if u < 2 * (k : Int) then .M
    else if u = 2 * (k : Int) then .J
    else if u = 2 * (k : Int) + 1 then .T1
    else if u = 2 * (k : Int) + 2 then .T2
    else if u = 2 * (k : Int) + 3 then .T3
    else if u = 2 * (k : Int) + 4 then .B0a
    else match c (i + 1) with | .B => .B0b | .X _ => .B1X

/-- Helper to evaluate `colState c z` when `pos c i ≤ z < pos c (i + 1)`. -/
theorem colState_at (c : Int → Sym) {i z : Int}
    (h1 : pos c i ≤ z) (h2 : z < pos c (i + 1)) :
    colState c z =
      let u := z - pos c i
      match c i with
      | .B =>
        if u = 0 then .B0a
        else match c (i + 1) with | .B => .B0b | .X _ => .B1X
      | .X k =>
        if u = 0 then (if k = 0 then .X00 else .H)
        else if u < 2 * (k : Int) then .M
        else if u = 2 * (k : Int) then .J
        else if u = 2 * (k : Int) + 1 then .T1
        else if u = 2 * (k : Int) + 2 then .T2
        else if u = 2 * (k : Int) + 3 then .T3
        else if u = 2 * (k : Int) + 4 then .B0a
        else match c (i + 1) with | .B => .B0b | .X _ => .B1X := by
  unfold colState
  rw [locate_unique h1 h2]

/-- **Bridge Lemma 1 (`colState_adj`):**
    For EVERY `c : Int → Sym`, `z ↦ colState c z` is a valid two-way infinite path in `G_10`. -/
theorem colState_adj (c : Int → Sym) (z : Int) :
    adj (colState c z) (colState c (z + 1)) = true := by
  have ⟨hlo, hhi⟩ := locate_spec c z
  generalize hi : locate c z = i at hlo hhi
  have hps := pos_succ c i
  have hcur := colState_at c hlo hhi
  by_cases hlast : z + 1 < pos c (i + 1)
  · have hnxt := colState_at c (show pos c i ≤ z + 1 by omega) hlast
    rw [hcur, hnxt]
    cases hc : c i with
    | B =>
      rw [hc] at hps; simp only [wid] at hps
      have hu : z - pos c i = 0 := by omega
      have hu' : z + 1 - pos c i = 1 := by omega
      simp only [hu, hu', ↓reduceIte, show (1 : Int) ≠ 0 by omega]
      cases c (i + 1) <;> dsimp only <;> decide
    | X k =>
      rw [hc] at hps; simp only [wid] at hps
      have hu_ge : 0 ≤ z - pos c i := by omega
      have hu_le : z - pos c i ≤ 2 * (k : Int) + 4 := by omega
      have hsucc : z + 1 - pos c i = (z - pos c i) + 1 := by omega
      rw [hsucc]
      generalize z - pos c i = u at hu_ge hu_le ⊢
      let f (x : Int) (nxt : ColState) : ColState :=
        if x = 0 then (if k = 0 then ColState.X00 else ColState.H)
        else if x < 2 * (k : Int) then ColState.M
        else if x = 2 * (k : Int) then ColState.J
        else if x = 2 * (k : Int) + 1 then ColState.T1
        else if x = 2 * (k : Int) + 2 then ColState.T2
        else if x = 2 * (k : Int) + 3 then ColState.T3
        else if x = 2 * (k : Int) + 4 then ColState.B0a
        else nxt
      have hf : ∀ nxt, (nxt = .B0b ∨ nxt = .B1X) → adj (f u nxt) (f (u + 1) nxt) = true := by
        intro nxt hnxt
        have eval_f : ∀ (x : Int) (t : ColState),
            (x = 0 ∧ k = 0 ∧ t = .X00) ∨ (x = 0 ∧ k ≠ 0 ∧ t = .H) ∨
            (1 ≤ x ∧ x < 2 * (k : Int) ∧ t = .M) ∨ (0 < k ∧ x = 2 * (k : Int) ∧ t = .J) ∨
            (x = 2 * (k : Int) + 1 ∧ t = .T1) ∨ (x = 2 * (k : Int) + 2 ∧ t = .T2) ∨
            (x = 2 * (k : Int) + 3 ∧ t = .T3) ∨ (x = 2 * (k : Int) + 4 ∧ t = .B0a) ∨
            (x = 2 * (k : Int) + 5 ∧ t = nxt) → f x nxt = t := by
          intro x t h
          rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ |
                        ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · simp [f, h1, h2]
          · simp [f, h1, h2]
          · unfold f; rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          · unfold f; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          · unfold f; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          · unfold f; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          · unfold f; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          · unfold f; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          · unfold f; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        by_cases h0 : u = 0
        · by_cases hk : k = 0
          · rw [eval_f u .X00 (Or.inl ⟨h0, hk, rfl⟩),
                eval_f (u + 1) .T1 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, rfl⟩)]; decide
          · rw [eval_f u .H (Or.inr <| Or.inl ⟨h0, hk, rfl⟩),
                eval_f (u + 1) .M (Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega, rfl⟩)]; decide
        · by_cases hm : u < 2 * (k : Int) - 1
          · rw [eval_f u .M (Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega, rfl⟩),
                eval_f (u + 1) .M (Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega, rfl⟩)]; decide
          · by_cases hmj : u = 2 * (k : Int) - 1
            · rw [eval_f u .M (Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega, rfl⟩),
                  eval_f (u + 1) .J (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega, rfl⟩)]; decide
            · by_cases hj : u = 2 * (k : Int)
              · rw [eval_f u .J (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, hj, rfl⟩),
                    eval_f (u + 1) .T1 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, rfl⟩)]; decide
              · by_cases ht1 : u = 2 * (k : Int) + 1
                · rw [eval_f u .T1 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨ht1, rfl⟩),
                      eval_f (u + 1) .T2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, rfl⟩)]; decide
                · by_cases ht2 : u = 2 * (k : Int) + 2
                  · rw [eval_f u .T2 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨ht2, rfl⟩),
                        eval_f (u + 1) .T3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, rfl⟩)]; decide
                  · by_cases ht3 : u = 2 * (k : Int) + 3
                    · rw [eval_f u .T3 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨ht3, rfl⟩),
                          eval_f (u + 1) .B0a (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, rfl⟩)]; decide
                    · rw [eval_f u .B0a (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, rfl⟩),
                          eval_f (u + 1) nxt (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨by omega, rfl⟩)]
                      rcases hnxt with rfl | rfl <;> decide
      cases c (i + 1)
      · exact hf .B0b (Or.inl rfl)
      · exact hf .B1X (Or.inr rfl)
  · -- Seam transition: z + 1 = pos c (i + 1)
    have hzeq : z + 1 = pos c (i + 1) := by omega
    have hnxt := colState_at c (i := i + 1) (z := z + 1) (by omega)
      (by have := pos_mono_step c (i + 1); omega)
    rw [hcur, hnxt]
    have hcur_seam :
        (match c i with
        | .B => if z - pos c i = 0 then ColState.B0a else match c (i + 1) with | .B => ColState.B0b | .X _ => ColState.B1X
        | .X k => if z - pos c i = 0 then (if k = 0 then ColState.X00 else ColState.H)
          else if z - pos c i < 2 * (k : Int) then ColState.M
          else if z - pos c i = 2 * (k : Int) then ColState.J
          else if z - pos c i = 2 * (k : Int) + 1 then ColState.T1
          else if z - pos c i = 2 * (k : Int) + 2 then ColState.T2
          else if z - pos c i = 2 * (k : Int) + 3 then ColState.T3
          else if z - pos c i = 2 * (k : Int) + 4 then ColState.B0a
          else match c (i + 1) with | .B => ColState.B0b | .X _ => ColState.B1X) =
        (match c (i + 1) with | .B => ColState.B0b | .X _ => ColState.B1X) := by
      cases hc : c i with
      | B =>
        rw [hc] at hps; simp only [wid] at hps
        simp only [show z - pos c i ≠ 0 by omega, ↓reduceIte]
      | X k =>
        rw [hc] at hps; simp only [wid] at hps
        simp only [show z - pos c i ≠ 0 by omega,
          show ¬(z - pos c i < 2 * (k : Int)) by omega,
          show z - pos c i ≠ 2 * (k : Int) by omega,
          show z - pos c i ≠ 2 * (k : Int) + 1 by omega,
          show z - pos c i ≠ 2 * (k : Int) + 2 by omega,
          show z - pos c i ≠ 2 * (k : Int) + 3 by omega,
          show z - pos c i ≠ 2 * (k : Int) + 4 by omega, ↓reduceIte]
    rw [hcur_seam]
    have hu0 : z + 1 - pos c (i + 1) = 0 := by omega
    cases c (i + 1) with
    | B => simp only [hu0, ↓reduceIte]; decide
    | X k' =>
      cases k' with
      | zero => simp only [hu0, ↓reduceIte]; decide
      | succ n => simp only [hu0, show n + 1 ≠ 0 by omega, ↓reduceIte]; decide

/-- Visits made by piece `i` on lap `m` at square `(a, b)`. -/
def vis (c : Int → Sym) (m i a b : Int) : List Bool :=
  v0 (c i) (a - (pos c i - m)) (b - m)

/-- Total chronological visits at square `(a, b)` during lap `m`. -/
def lapv (c : Int → Sym) (m a b : Int) : List Bool :=
  vis c m (locate c (a + m)) a b ++ vis c m (locate c (a + m) + 1) a b

theorem v0_eq_nil_of_outside (p : Sym) (u y : Int) (h : u < -1 ∨ wid p ≤ u) :
    v0 p u y = [] := by
  rw [v0_eq_v0Form]
  cases p with
  | B =>
    simp only [wid] at h
    cases u with
    | ofNat n =>
      cases n with
      | zero => change (0 : Int) < -1 ∨ 2 ≤ (0 : Int) at h; omega
      | succ n =>
        cases n with
        | zero => change (1 : Int) < -1 ∨ 2 ≤ (1 : Int) at h; omega
        | succ _ => rfl
    | negSucc _ => rfl
  | X k =>
    simp only [wid] at h
    simp only [v0Form, show u ≠ -1 by omega, show u ≠ 0 by omega,
      show ¬(1 ≤ u ∧ u < 2 * (k : Int)) by omega,
      show u ≠ 2 * (k : Int) by omega,
      show u ≠ 2 * (k : Int) + 1 by omega,
      show u ≠ 2 * (k : Int) + 2 by omega,
      show u ≠ 2 * (k : Int) + 3 by omega,
      show ¬(u = 2 * (k : Int) + 4 ∨ u = 2 * (k : Int) + 5) by omega,
      and_false, ↓reduceIte]

theorem vis_eq_nil_of_ne (c : Int → Sym) (m i a b : Int)
    (h1 : i ≠ locate c (a + m)) (h2 : i ≠ locate c (a + m) + 1) :
    vis c m i a b = [] := by
  unfold vis
  apply v0_eq_nil_of_outside
  have ⟨hl, hr⟩ := locate_spec c (a + m)
  by_cases hlt : i < locate c (a + m)
  · right
    have hle := pos_le_of_le c (show i + 1 ≤ locate c (a + m) by omega)
    rw [pos_succ] at hle
    omega
  · left
    have hgt : locate c (a + m) + 2 ≤ i := by omega
    have hle := pos_le_of_le c hgt
    have hstep := pos_mono_step c (locate c (a + m) + 1)
    rw [show locate c (a + m) + 1 + 1 = locate c (a + m) + 2 by omega] at hstep
    omega

/-- **Bridge Lemma 2 (`lapv_eq_colVec`):**
    The exact single-lap visit list `lapv c m a b` equals `colVec (colState c (a + m)) (b - m)`. -/
theorem lapv_eq_colVec (c : Int → Sym) (m a b : Int) :
    lapv c m a b = colVec (colState c (a + m)) (b - m) := by
  unfold lapv vis
  have ⟨hlo, hhi⟩ := locate_spec c (a + m)
  generalize hi : locate c (a + m) = i at hlo hhi ⊢
  have hps := pos_succ c i
  have hcs := colState_at c hlo hhi
  rw [hcs]
  have hu1 : a - (pos c i - m) = a + m - pos c i := by omega
  have hu2 : a - (pos c (i + 1) - m) = (a + m - pos c i) - wid (c i) := by omega
  rw [hu1, hu2, v0_eq_v0Form, v0_eq_v0Form]
  have hu_ge : 0 ≤ a + m - pos c i := by omega
  have hu_lt : a + m - pos c i < wid (c i) := by omega
  generalize a + m - pos c i = u at hu_ge hu_lt ⊢
  generalize b - m = r
  by_cases hr : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3
  · cases hc : c i with
    | B =>
      rw [hc] at hps; simp only [wid] at hps ⊢
      have hu_rng : u = 0 ∨ u = 1 := by omega
      rcases hu_rng with hu0 | hu1'
      · rw [hu0]
        have hnil : v0Form (c (i + 1)) (0 - 2) r = [] := by
          rw [← v0_eq_v0Form]; exact v0_eq_nil_of_outside _ _ _ (Or.inl (by omega))
        rw [hnil, List.append_nil]
        simp only [↓reduceIte]
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
      · rw [hu1']
        cases c (i + 1) with
        | B => rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
        | X k' =>
          simp only [show (1 : Int) ≠ 0 by omega, ↓reduceIte]
          have hm1 : (1 : Int) - 2 = -1 := by omega
          rw [hm1]
          have hX : v0Form (.X k') (-1) r = (if r = -1 then [R] else if r = 0 then [R, L] else if r = 1 then [L] else []) := by
            simp only [v0Form, ↓reduceIte]
          rw [hX]
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    | X k =>
      rw [hc] at hps; simp only [wid] at hps ⊢
      have hu_rng : 0 ≤ u ∧ u ≤ 2 * (k : Int) + 5 := by omega
      by_cases hlast : u = 2 * (k : Int) + 5
      · rw [hlast]
        have hm1 : 2 * (k : Int) + 5 - (6 + 2 * (k : Int)) = -1 := by omega
        rw [hm1]
        have hL : v0Form (.X k) (2 * (k : Int) + 5) r = (if r = 0 then [L] else if r = 1 then [R] else []) := by
          simp only [v0Form, show 2 * (k : Int) + 5 ≠ -1 by omega, show 2 * (k : Int) + 5 ≠ 0 by omega,
            show ¬(1 ≤ 2 * (k : Int) + 5 ∧ 2 * (k : Int) + 5 < 2 * (k : Int)) by omega,
            show 2 * (k : Int) + 5 ≠ 2 * (k : Int) by omega,
            show 2 * (k : Int) + 5 ≠ 2 * (k : Int) + 1 by omega,
            show 2 * (k : Int) + 5 ≠ 2 * (k : Int) + 2 by omega,
            show 2 * (k : Int) + 5 ≠ 2 * (k : Int) + 3 by omega,
            or_true, and_false, ↓reduceIte]
        rw [hL]
        simp only [show 2 * (k : Int) + 5 ≠ 0 by omega,
          show ¬(2 * (k : Int) + 5 < 2 * (k : Int)) by omega,
          show 2 * (k : Int) + 5 ≠ 2 * (k : Int) by omega,
          show 2 * (k : Int) + 5 ≠ 2 * (k : Int) + 1 by omega,
          show 2 * (k : Int) + 5 ≠ 2 * (k : Int) + 2 by omega,
          show 2 * (k : Int) + 5 ≠ 2 * (k : Int) + 3 by omega,
          show 2 * (k : Int) + 5 ≠ 2 * (k : Int) + 4 by omega, ↓reduceIte]
        cases c (i + 1) with
        | B => rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
        | X k' =>
          have hX : v0Form (.X k') (-1) r = (if r = -1 then [R] else if r = 0 then [R, L] else if r = 1 then [L] else []) := by
            simp only [v0Form, ↓reduceIte]
          rw [hX]; dsimp only
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
      · have hnil : v0Form (c (i + 1)) (u - (6 + 2 * (k : Int))) r = [] := by
          rw [← v0_eq_v0Form]; exact v0_eq_nil_of_outside _ _ _ (Or.inl (by omega))
        rw [hnil, List.append_nil]
        by_cases h0 : u = 0
        · rw [h0]
          by_cases hk : k = 0
          · subst hk
            simp only [↓reduceIte]
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
          · simp only [v0Form, show (0 : Int) ≠ -1 by omega, hk, show 0 < k by omega, and_true, ↓reduceIte]
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> ((try dsimp only); decide)
        · by_cases hm : u < 2 * (k : Int)
          · simp only [v0Form, show u ≠ -1 by omega, h0, show 1 ≤ u by omega, hm,
              and_true, and_false, ↓reduceIte]
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> ((try dsimp only); decide)
          · by_cases hj : u = 2 * (k : Int)
            · have hk0 : 0 < k := by omega
              simp only [v0Form, hj, show 2 * (k : Int) ≠ -1 by omega, show 2 * (k : Int) ≠ 0 by omega,
                show ¬(2 * (k : Int) < 2 * (k : Int)) by omega, hk0, and_true, and_false, ↓reduceIte]
              rcases hr with rfl | rfl | rfl | rfl | rfl <;> ((try dsimp only); decide)
            · by_cases ht1 : u = 2 * (k : Int) + 1
              · simp only [v0Form, ht1, show 2 * (k : Int) + 1 ≠ -1 by omega, show 2 * (k : Int) + 1 ≠ 0 by omega,
                  show ¬(2 * (k : Int) + 1 < 2 * (k : Int)) by omega,
                  show 2 * (k : Int) + 1 ≠ 2 * (k : Int) by omega, and_false, ↓reduceIte]
                rcases hr with rfl | rfl | rfl | rfl | rfl <;> ((try dsimp only); decide)
              · by_cases ht2 : u = 2 * (k : Int) + 2
                · simp only [v0Form, ht2, show 2 * (k : Int) + 2 ≠ -1 by omega, show 2 * (k : Int) + 2 ≠ 0 by omega,
                    show ¬(2 * (k : Int) + 2 < 2 * (k : Int)) by omega,
                    show 2 * (k : Int) + 2 ≠ 2 * (k : Int) by omega,
                    show 2 * (k : Int) + 2 ≠ 2 * (k : Int) + 1 by omega, and_false, ↓reduceIte]
                  rcases hr with rfl | rfl | rfl | rfl | rfl <;> ((try dsimp only); decide)
                · by_cases ht3 : u = 2 * (k : Int) + 3
                  · simp only [v0Form, ht3, show 2 * (k : Int) + 3 ≠ -1 by omega, show 2 * (k : Int) + 3 ≠ 0 by omega,
                      show ¬(2 * (k : Int) + 3 < 2 * (k : Int)) by omega,
                      show 2 * (k : Int) + 3 ≠ 2 * (k : Int) by omega,
                      show 2 * (k : Int) + 3 ≠ 2 * (k : Int) + 1 by omega,
                      show 2 * (k : Int) + 3 ≠ 2 * (k : Int) + 2 by omega, and_false, ↓reduceIte]
                    rcases hr with rfl | rfl | rfl | rfl | rfl <;> ((try dsimp only); decide)
                  · have hb0 : u = 2 * (k : Int) + 4 := by omega
                    simp only [v0Form, hb0, show 2 * (k : Int) + 4 ≠ -1 by omega, show 2 * (k : Int) + 4 ≠ 0 by omega,
                      show ¬(2 * (k : Int) + 4 < 2 * (k : Int)) by omega,
                      show 2 * (k : Int) + 4 ≠ 2 * (k : Int) by omega,
                      show 2 * (k : Int) + 4 ≠ 2 * (k : Int) + 1 by omega,
                      show 2 * (k : Int) + 4 ≠ 2 * (k : Int) + 2 by omega,
                      show 2 * (k : Int) + 4 ≠ 2 * (k : Int) + 3 by omega,
                      true_or, and_false, ↓reduceIte]
                    rcases hr with rfl | rfl | rfl | rfl | rfl <;> ((try dsimp only); decide)
  · -- r ∉ {-1, 0, 1, 2, 3}: both sides are []
    have hvf : ∀ p : Sym, ∀ x : Int, v0Form p x r = [] := by
      intro p x
      cases p with
      | B => unfold v0Form; split <;> first | contradiction | omega | rfl
      | X k =>
        simp only [v0Form,
          eq_false (show r ≠ -1 by omega), eq_false (show r ≠ 0 by omega),
          eq_false (show r ≠ 1 by omega), eq_false (show r ≠ 2 by omega),
          eq_false (show r ≠ 3 by omega), or_self, ↓reduceIte, ite_self]
    have hcv : ∀ s : ColState, colVec s r = [] := by
      intro s; cases s <;> unfold colVec <;> split <;> first | omega | rfl
    rw [hvf, hvf, hcv]; rfl

/-- Chronological visit history of square `(a, b)` over all laps strictly before lap `m`. -/
def histBefore (c : Int → Sym) (m a b : Int) : List Bool :=
  let s := colState c
  let z := a + b
  if m ≤ b - 3 then []
  else if m = b - 2 then colVec (s (z - 3)) 3
  else if m = b - 1 then colVec (s (z - 3)) 3 ++ colVec (s (z - 2)) 2
  else if m = b     then colVec (s (z - 3)) 3 ++ colVec (s (z - 2)) 2 ++ colVec (s (z - 1)) 1
  else if m = b + 1 then colVec (s (z - 3)) 3 ++ colVec (s (z - 2)) 2 ++ colVec (s (z - 1)) 1 ++ colVec (s z) 0
  else hist5 (s (z - 3)) (s (z - 2)) (s (z - 1)) (s z) (s (z + 1))

/-- The infinite-alphabet copying wall board before lap `m`. -/
def wall (c : Int → Sym) (m : Int) : Board :=
  fun a b => par false (histBefore c m a b)

/-- **White Exterior:** All rows `b ≥ m + 3` are completely white before lap `m`. -/
theorem wall_white_exterior (c : Int → Sym) (m a b : Int) (h : m + 3 ≤ b) :
    wall c m a b = false := by
  unfold wall histBefore
  simp only [show m ≤ b - 3 by omega, ↓reduceIte, par]

/-- **Exact `(-1, 1)` Rigid Shift per Lap:** `wall c (m + 1) a b = wall c m (a + 1) (b - 1)`. -/
theorem wall_shift (c : Int → Sym) (m a b : Int) :
    wall c (m + 1) a b = wall c m (a + 1) (b - 1) := by
  unfold wall histBefore
  have hz : a + b = (a + 1) + (b - 1) := by omega
  rw [hz]
  repeat (first | omega | rfl | split)

/-- **Global Lap Consistency (`wall_lap_good`):**
    For EVERY `c : Int → Sym`, lap `m`, and square `(a, b)`, the lap-`m` visits `lapv c m a b`
    strictly alternate starting from `wall c m a b`, and flip the square to `wall c (m + 1) a b`. -/
theorem wall_lap_good (c : Int → Sym) (m a b : Int) :
    good (wall c m a b) (lapv c m a b) = true ∧
    par (wall c m a b) (lapv c m a b) = wall c (m + 1) a b := by
  rw [lapv_eq_colVec]
  have h5 := markov_orbit_good (colState c) (colState_adj c) (a + b)
  unfold hist5 at h5
  have hpar_app : ∀ (b0 : Bool) (l1 l2 : List Bool), par b0 (l1 ++ l2) = par (par b0 l1) l2 := by
    intro b0 l1 l2
    induction l1 generalizing b0 with
    | nil => rfl
    | cons _ _ ih => exact ih (!b0)
  have hcv_nil : ∀ s r, (r < -1 ∨ 3 < r) → colVec s r = [] := by
    intro s r hr; cases s <;> unfold colVec <;> split <;> first | omega | rfl
  unfold wall histBefore
  by_cases h1 : m ≤ b - 3
  · by_cases heq : m = b - 3
    · rw [heq]
      have hidx : a + (b - 3) = a + b - 3 := by omega
      have hrow : b - (b - 3) = 3 := by omega
      have hm1 : b - 3 + 1 = b - 2 := by omega
      rw [hidx, hrow, hm1]
      simp only [show b - 3 ≤ b - 3 by omega, show ¬(b - 2 ≤ b - 3) by omega, ↓reduceIte, par]
      simp only [List.append_assoc, good_append, Bool.and_eq_true] at h5
      exact ⟨h5.1, trivial⟩
    · have hnil' : colVec (colState c (a + m)) (b - m) = [] := hcv_nil _ _ (Or.inr (by omega))
      simp only [show m ≤ b - 3 by omega, show m + 1 ≤ b - 3 by omega, ↓reduceIte, hnil', good, par]
      exact ⟨trivial, trivial⟩
  · by_cases h2 : m = b - 2
    · rw [h2]
      have hidx : a + (b - 2) = a + b - 2 := by omega
      have hrow : b - (b - 2) = 2 := by omega
      have hm1 : b - 2 + 1 = b - 1 := by omega
      rw [hidx, hrow, hm1]
      simp only [show ¬(b - 2 ≤ b - 3) by omega, show ¬(b - 1 ≤ b - 3) by omega,
        show b - 1 ≠ b - 2 by omega, ↓reduceIte]
      simp only [List.append_assoc, good_append, Bool.and_eq_true] at h5
      exact ⟨h5.2.1, (hpar_app _ _ _).symm⟩
    · by_cases h3 : m = b - 1
      · rw [h3]
        have hidx : a + (b - 1) = a + b - 1 := by omega
        have hrow : b - (b - 1) = 1 := by omega
        have hm1 : b - 1 + 1 = b := by omega
        rw [hidx, hrow, hm1]
        simp only [show ¬(b - 1 ≤ b - 3) by omega, show b - 1 ≠ b - 2 by omega,
          show ¬(b ≤ b - 3) by omega, show b ≠ b - 2 by omega, show b ≠ b - 1 by omega, ↓reduceIte]
        simp only [good_append, Bool.and_eq_true] at h5
        exact ⟨h5.1.1.2, (hpar_app _ _ _).symm⟩
      · by_cases h4 : m = b
        · rw [h4]
          have hrow : b - b = 0 := by omega
          rw [hrow]
          simp only [show ¬(b ≤ b - 3) by omega, show b ≠ b - 2 by omega, show b ≠ b - 1 by omega,
            show ¬(b + 1 ≤ b - 3) by omega, show b + 1 ≠ b - 2 by omega, show b + 1 ≠ b - 1 by omega,
            show b + 1 ≠ b by omega, ↓reduceIte]
          simp only [good_append, Bool.and_eq_true] at h5
          exact ⟨h5.1.2, (hpar_app _ _ _).symm⟩
        · by_cases h5' : m = b + 1
          · rw [h5']
            have hidx : a + (b + 1) = a + b + 1 := by omega
            have hrow : b - (b + 1) = -1 := by omega
            have hm1 : b + 1 + 1 = b + 2 := by omega
            rw [hidx, hrow, hm1]
            simp only [show ¬(b + 1 ≤ b - 3) by omega, show b + 1 ≠ b - 2 by omega,
              show b + 1 ≠ b - 1 by omega, show b + 1 ≠ b by omega,
              show ¬(b + 2 ≤ b - 3) by omega, show b + 2 ≠ b - 2 by omega,
              show b + 2 ≠ b - 1 by omega, show b + 2 ≠ b by omega,
              show b + 2 ≠ b + 1 by omega, ↓reduceIte]
            simp only [good_append, Bool.and_eq_true] at h5
            exact ⟨h5.2, (hpar_app _ _ _).symm⟩
          · have hnil : colVec (colState c (a + m)) (b - m) = [] := hcv_nil _ _ (Or.inl (by omega))
            simp only [show ¬(m ≤ b - 3) by omega, h2, h3, h4, h5',
              show ¬(m + 1 ≤ b - 3) by omega, show m + 1 ≠ b - 2 by omega,
              show m + 1 ≠ b - 1 by omega, show m + 1 ≠ b by omega,
              show m + 1 ≠ b + 1 by omega, ↓reduceIte, hnil, good, par]
            exact ⟨trivial, trivial⟩

/-- Board state on lap `m` right before piece `i0` begins (all pieces `< i0` have executed on lap `m`). -/
def boardAtPiece (c : Int → Sym) (m i0 : Int) : Board :=
  fun a b =>
    let j := locate c (a + m)
    if j + 1 < i0 then wall c (m + 1) a b
    else if j < i0 then par (wall c m a b) (vis c m j a b)
    else wall c m a b

/-- Concatenated turn word of `n` consecutive pieces starting at `i0`. -/
def segWord (c : Int → Sym) (i0 : Int) : Nat → List Bool
  | 0 => []
  | n + 1 => segWord c i0 n ++ word (c (i0 + n))

theorem boardAtPiece_single (c : Int → Sym) (m i0 : Int) :
    let st : AntState := { bd := boardAtPiece c m i0, x := pos c i0 - m, y := m, dx := 1, dy := 0 }
    let st' := antRun st (word (c i0)).length
    st'.x = pos c (i0 + 1) - m ∧ st'.y = m ∧ st'.dx = 1 ∧ st'.dy = 0 ∧
    (∀ a b, st'.bd a b = boardAtPiece c m (i0 + 1) a b) ∧
    (∀ (t : Nat) (ht : t < (word (c i0)).length),
      (antRun st t).bd (antRun st t).x (antRun st t).y = (word (c i0))[t]) := by
  intro st st'
  have hvl_eq : ∀ a b, vl (ev (word (c i0)) (pos c i0 - m) m 1 0) a b = vis c m i0 a b := by
    intro a b
    have hsh : ev (word (c i0)) (pos c i0 - m) m 1 0 =
        (ev (word (c i0)) 0 0 1 0).map (fun e => (e.1 + (pos c i0 - m), e.2.1 + m, e.2.2)) := by
      simpa using ev_shift (word (c i0)) 0 0 (pos c i0 - m) m 1 0
    rw [hsh, vl_shift]; rfl
  have hgood : ∀ a b, good (st.bd a b) (vl (ev (word (c i0)) st.x st.y st.dx st.dy) a b) = true := by
    intro a b
    change good (boardAtPiece c m i0 a b) (vl (ev (word (c i0)) (pos c i0 - m) m 1 0) a b) = true
    rw [hvl_eq]
    have hlap := wall_lap_good c m a b
    unfold lapv at hlap
    rw [good_append, Bool.and_eq_true] at hlap
    unfold boardAtPiece
    by_cases h1 : locate c (a + m) = i0
    · rw [h1]
      simp only [show ¬(i0 + 1 < i0) by omega, show ¬(i0 < i0) by omega, ↓reduceIte]
      simpa [h1] using hlap.1.1
    · by_cases h2 : locate c (a + m) + 1 = i0
      · rw [show locate c (a + m) = i0 - 1 by omega]
        simp only [show ¬(i0 - 1 + 1 < i0) by omega, show i0 - 1 < i0 by omega, ↓reduceIte]
        have hloc : locate c (a + m) = i0 - 1 := by omega
        simpa [hloc, show i0 - 1 + 1 = i0 by omega] using hlap.1.2
      · rw [vis_eq_nil_of_ne c m i0 a b (fun h => h1 h.symm) (fun h => h2 h.symm)]
        rfl
  have hrun := antRun_of_good (word (c i0)) st hgood
  have hfin : fin (word (c i0)) (pos c i0 - m) m 1 0 = (pos c (i0 + 1) - m, m, 1, 0) := by
    have hsh := fin_shift (word (c i0)) 0 0 (pos c i0 - m) m 1 0
    simp only [Int.zero_add, fin_word] at hsh
    rw [hsh, pos_succ]
    refine Prod.ext (by omega) rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, hrun.2.2.2.2.2⟩
  · rw [hrun.1, hfin]
  · rw [hrun.2.1, hfin]
  · rw [hrun.2.2.1, hfin]
  · rw [hrun.2.2.2.1, hfin]
  · intro a b
    rw [hrun.2.2.2.2.1 a b]
    change par (boardAtPiece c m i0 a b) (vl (ev (word (c i0)) (pos c i0 - m) m 1 0) a b) =
      boardAtPiece c m (i0 + 1) a b
    rw [hvl_eq]
    have hlap := wall_lap_good c m a b
    unfold lapv at hlap
    have hpar_app : ∀ (b0 : Bool) (l1 l2 : List Bool), par b0 (l1 ++ l2) = par (par b0 l1) l2 := by
      intro b0 l1 l2
      induction l1 generalizing b0 with
      | nil => rfl
      | cons _ _ ih => exact ih (!b0)
    rw [hpar_app] at hlap
    unfold boardAtPiece
    by_cases h1 : locate c (a + m) = i0
    · rw [h1]
      simp only [show ¬(i0 + 1 < i0) by omega, show ¬(i0 < i0) by omega,
        show ¬(i0 + 1 < i0 + 1) by omega, show i0 < i0 + 1 by omega, ↓reduceIte]
    · by_cases h2 : locate c (a + m) + 1 = i0
      · have hloc : locate c (a + m) = i0 - 1 := by omega
        rw [hloc]
        simp only [show ¬(i0 - 1 + 1 < i0) by omega, show i0 - 1 < i0 by omega,
          show i0 - 1 + 1 < i0 + 1 by omega, ↓reduceIte]
        simpa [hloc, show i0 - 1 + 1 = i0 by omega] using hlap.2
      · rw [vis_eq_nil_of_ne c m i0 a b (fun h => h1 h.symm) (fun h => h2 h.symm)]
        simp only [par]
        by_cases hlt1 : locate c (a + m) + 1 < i0
        · simp only [hlt1, show locate c (a + m) + 1 < i0 + 1 by omega, ↓reduceIte]
        · simp only [hlt1, show ¬(locate c (a + m) < i0) by omega,
            show ¬(locate c (a + m) + 1 < i0 + 1) by omega,
            show ¬(locate c (a + m) < i0 + 1) by omega, ↓reduceIte]

theorem antRun_add (s : AntState) (n1 n2 : Nat) :
    antRun s (n1 + n2) = antRun (antRun s n1) n2 := by
  induction n1 generalizing s with
  | zero => simp [antRun]
  | succ n1 ih =>
    rw [Nat.succ_add, antRun, antRun, ih]

/-- **Main 2D Langton's Ant Execution Theorem (`antRun_segment`):**
    For EVERY `c : Int → Sym`, lap `m : Int`, starting piece `i0 : Int`, and segment length `n : Nat`,
    running actual 2D Langton's ant from `(pos c i0 - m, m)` facing East `(1, 0)` on `boardAtPiece c m i0`
    for `(segWord c i0 n).length` steps arrives at `(pos c (i0 + n) - m, m)` facing East `(1, 0)`
    with exact board `boardAtPiece c m (i0 + n)`, making the exact turn `(segWord c i0 n)[t]` at every
    intermediate step `0 ≤ t < (segWord c i0 n).length`.
    In particular, every square `(a, b)` in the interior (`pos c i0 - m ≤ a < pos c (i0 + n) - m - 1`)
    transitions from `wall c m a b` to `wall c (m + 1) a b = wall c m (a + 1) (b - 1)`. -/
theorem antRun_segment (c : Int → Sym) (m i0 : Int) (n : Nat) :
    let st : AntState := { bd := boardAtPiece c m i0, x := pos c i0 - m, y := m, dx := 1, dy := 0 }
    let st' := antRun st (segWord c i0 n).length
    st'.x = pos c (i0 + n) - m ∧ st'.y = m ∧ st'.dx = 1 ∧ st'.dy = 0 ∧
    (∀ a b, st'.bd a b = boardAtPiece c m (i0 + n) a b) ∧
    (∀ (t : Nat) (ht : t < (segWord c i0 n).length),
      (antRun st t).bd (antRun st t).x (antRun st t).y = (segWord c i0 n)[t]) := by
  induction n with
  | zero =>
    simp [segWord, antRun]
  | succ n ih =>
    intro st st'
    dsimp only at ih
    rcases ih with ⟨hx, hy, hdx, hdy, hbd, hturns⟩
    have hmid : antRun st (segWord c i0 n).length =
        { bd := boardAtPiece c m (i0 + n), x := pos c (i0 + n) - m, y := m, dx := 1, dy := 0 } := by
      cases hs : antRun st (segWord c i0 n).length
      change (antRun st (segWord c i0 n).length).x = _ at hx
      change (antRun st (segWord c i0 n).length).y = _ at hy
      change (antRun st (segWord c i0 n).length).dx = _ at hdx
      change (antRun st (segWord c i0 n).length).dy = _ at hdy
      change ∀ a b, (antRun st (segWord c i0 n).length).bd a b = _ at hbd
      rw [hs] at hx hy hdx hdy hbd
      dsimp only at hx hy hdx hdy hbd
      subst hx; subst hy; subst hdx; subst hdy
      congr 1
      funext a b; exact hbd a b
    have hstep := boardAtPiece_single c m (i0 + n)
    have hidx : i0 + ((n + 1 : Nat) : Int) = (i0 + n) + 1 := by omega
    have hst'_eq : st' = antRun
        { bd := boardAtPiece c m (i0 + n), x := pos c (i0 + n) - m, y := m, dx := 1, dy := 0 }
        (word (c (i0 + n))).length := by
      change antRun st (segWord c i0 n ++ word (c (i0 + n))).length = _
      rw [List.length_append, antRun_add, hmid]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst'_eq, hidx]; exact hstep.1
    · rw [hst'_eq]; exact hstep.2.1
    · rw [hst'_eq]; exact hstep.2.2.1
    · rw [hst'_eq]; exact hstep.2.2.2.1
    · rw [hst'_eq, hidx]; exact hstep.2.2.2.2.1
    · intro t ht
      simp only [segWord] at ht ⊢
      by_cases hlt : t < (segWord c i0 n).length
      · rw [List.getElem_append_left hlt]
        exact hturns t hlt
      · have hge : (segWord c i0 n).length ≤ t := by omega
        have ht_sub : t - (segWord c i0 n).length < (word (c (i0 + n))).length := by
          rw [List.length_append] at ht; omega
        rw [List.getElem_append_right hge]
        have ht_split : t = (segWord c i0 n).length + (t - (segWord c i0 n).length) := by omega
        conv => lhs; rw [ht_split, antRun_add, hmid]
        exact hstep.2.2.2.2.2 (t - (segWord c i0 n).length) ht_sub

/-- **Exact Interior Copy Corollary:** After running `segWord c i0 n`, every column `a` strictly inside
    `[pos c i0 - m, pos c (i0 + n - 1) - m)` carries the exact `(-1, 1)`-shifted board `wall c (m + 1) a b = wall c m (a + 1) (b - 1)`. -/
theorem boardAtPiece_interior (c : Int → Sym) (m i0 a b : Int) (n : Nat) (hn : 1 ≤ n)
    (hlo : pos c i0 - m ≤ a) (hhi : a < pos c (i0 + (n - 1 : Nat)) - m) :
    boardAtPiece c m i0 a b = wall c m a b ∧
    boardAtPiece c m (i0 + n) a b = wall c m (a + 1) (b - 1) := by
  have ⟨hl, hr⟩ := locate_spec c (a + m)
  have hge : i0 ≤ locate c (a + m) := by
    by_cases hlt : locate c (a + m) < i0
    · exfalso; have := pos_le_of_le c (show locate c (a + m) + 1 ≤ i0 by omega); omega
    · omega
  have hlt : locate c (a + m) + 1 < i0 + (n : Int) := by
    by_cases hge2 : i0 + ((n - 1 : Nat) : Int) ≤ locate c (a + m)
    · exfalso; have := pos_le_of_le c hge2; omega
    · omega
  refine ⟨?_, ?_⟩
  · unfold boardAtPiece
    simp only [show ¬(locate c (a + m) + 1 < i0) by omega, show ¬(locate c (a + m) < i0) by omega, ↓reduceIte]
  · unfold boardAtPiece
    simp only [hlt, ↓reduceIte]
    exact wall_shift c m a b

/-! ### Global Injectivity (`wall_injective`) -/

/-- Row `b = m + 2` reads `colState c (z)` ∈ `{X00, J, T1}` directly from `wall c m`. -/
theorem wall_top_read (c : Int → Sym) (m z : Int) :
    wall c m (z - m + 1) (m + 2) =
      (colState c z == .X00 || colState c z == .J || colState c z == .T1) := by
  unfold wall histBefore
  have hz : z - m + 1 + (m + 2) - 3 = z := by omega
  have hm1 : ¬(m ≤ m + 2 - 3) := by omega
  have hm2 : m = m + 2 - 2 := by omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hm1), ite_eq_left_iff.mpr (fun h => absurd hm2 h), hz]
  exact colVec_top (colState c z) (mem_allStates _)

/-- Frozen wake row `b = m - 2` reads piece-start type (`B` → `false`, `X k` → `true`) directly from `wall c m`. -/
theorem wall_wake_read (c : Int → Sym) (m z : Int) :
    (colState c (z - 1) = .B0b → colState c z = .B0a → wall c m (z - m + 1) (m - 2) = false) ∧
    (colState c (z - 1) = .B1X → (colState c z = .X00 ∨ colState c z = .H) → wall c m (z - m + 1) (m - 2) = true) := by
  unfold wall histBefore
  have hz : z - m + 1 + (m - 2) = z - 1 := by omega
  simp only [show ¬(m ≤ m - 2 - 3) by omega, show m ≠ m - 2 - 2 by omega,
    show m ≠ m - 2 - 1 by omega, show m ≠ m - 2 by omega, show m ≠ m - 2 + 1 by omega, ↓reduceIte, hz]
  have hmem : ∀ s1 s2, adj s1 s2 = true → s2 ∈ nextStates s1 := fun _ _ h => List.mem_of_elem_eq_true h
  have h1 : colState c (z - 1 - 2) ∈ nextStates (colState c (z - 1 - 3)) := by
    have := hmem _ _ (colState_adj c (z - 1 - 3)); rwa [show z - 1 - 3 + 1 = z - 1 - 2 by omega] at this
  have h2 : colState c (z - 1 - 1) ∈ nextStates (colState c (z - 1 - 2)) := by
    have := hmem _ _ (colState_adj c (z - 1 - 2)); rwa [show z - 1 - 2 + 1 = z - 1 - 1 by omega] at this
  have h3 : colState c (z - 1) ∈ nextStates (colState c (z - 1 - 1)) := by
    have := hmem _ _ (colState_adj c (z - 1 - 1)); rwa [show z - 1 - 1 + 1 = z - 1 by omega] at this
  have h4 : colState c (z - 1 + 1) ∈ nextStates (colState c (z - 1)) := hmem _ _ (colState_adj c (z - 1))
  have hm := markov5_read_start (colState c (z - 1 - 3)) (mem_allStates _) _ h1 _ h2 _ h3 _ h4
  have hz1 : z - 1 + 1 = z := by omega
  rw [hz1] at hm ⊢
  exact ⟨hm.1, hm.2.1⟩

/-- Helper: given `pos c i = pos c' i` and identical `wall`s, `c i = c' i`. -/
theorem sym_eq_of_wall_eq_right {c c' : Int → Sym} {m i : Int}
    (hw : ∀ a b, wall c m a b = wall c' m a b) (hpos : pos c i = pos c' i) :
    c i = c' i := by
  let z := pos c i
  have htop : ∀ d : Int,
      (colState c (z + d) == .X00 || colState c (z + d) == .J || colState c (z + d) == .T1) =
      (colState c' (z + d) == .X00 || colState c' (z + d) == .J || colState c' (z + d) == .T1) := by
    intro d
    rw [← wall_top_read c m (z + d), ← wall_top_read c' m (z + d), hw]
  have hseam : ∀ (f : Int → Sym) (j : Int),
      (f j = .B → colState f (pos f j - 1) = .B0b ∧ colState f (pos f j) = .B0a) ∧
      (∀ k, f j = .X k → colState f (pos f j - 1) = .B1X ∧ (colState f (pos f j) = .X00 ∨ colState f (pos f j) = .H)) := by
    intro f j
    have hps := pos_succ f (j - 1)
    have hjm : j - 1 + 1 = j := by omega
    rw [hjm] at hps
    have hcs_prev := colState_at f (i := j - 1) (z := pos f j - 1)
      (by have := wid_ge_two (f (j - 1)); omega) (by rw [hjm]; omega)
    have hcs_cur := colState_at f (i := j) (z := pos f j)
      (by omega) (by have := pos_mono_step f j; omega)
    rw [hjm] at hcs_prev
    have hprev_eq : colState f (pos f j - 1) = (match f j with | .B => .B0b | .X _ => .B1X) := by
      rw [hcs_prev]
      cases hf : f (j - 1) with
      | B => rw [hf] at hps; simp only [wid] at hps; simp only [show pos f j - 1 - pos f (j - 1) ≠ 0 by omega, ↓reduceIte]
      | X k =>
        rw [hf] at hps; simp only [wid] at hps
        simp only [show pos f j - 1 - pos f (j - 1) ≠ 0 by omega,
          show ¬(pos f j - 1 - pos f (j - 1) < 2 * (k : Int)) by omega,
          show pos f j - 1 - pos f (j - 1) ≠ 2 * (k : Int) by omega,
          show pos f j - 1 - pos f (j - 1) ≠ 2 * (k : Int) + 1 by omega,
          show pos f j - 1 - pos f (j - 1) ≠ 2 * (k : Int) + 2 by omega,
          show pos f j - 1 - pos f (j - 1) ≠ 2 * (k : Int) + 3 by omega,
          show pos f j - 1 - pos f (j - 1) ≠ 2 * (k : Int) + 4 by omega, ↓reduceIte]
    refine ⟨fun hB => ⟨by rw [hprev_eq, hB], by rw [hcs_cur, hB]; simp⟩, fun k hX => ⟨by rw [hprev_eq, hX], ?_⟩⟩
    rw [hcs_cur, hX]; simp only [Int.sub_self, ↓reduceIte]
    cases k <;> simp
  have hwake_eq : wall c m (z - m + 1) (m - 2) = wall c' m (z - m + 1) (m - 2) := hw _ _
  have htop_X : ∀ (f : Int → Sym) (j : Int) (k : Nat), f j = .X k →
      (colState f (pos f j + 2 * (k : Int)) == .X00 || colState f (pos f j + 2 * (k : Int)) == .J || colState f (pos f j + 2 * (k : Int)) == .T1) = true ∧
      ∀ d : Int, 0 ≤ d → d < 2 * (k : Int) →
        (colState f (pos f j + d) == .X00 || colState f (pos f j + d) == .J || colState f (pos f j + d) == .T1) = false := by
    intro f j k hX
    have hps := pos_succ f j
    rw [hX] at hps; simp only [wid] at hps
    constructor
    · have hcs := colState_at f (i := j) (z := pos f j + 2 * (k : Int)) (by omega) (by omega)
      rw [hcs, hX]
      cases k with
      | zero => simp
      | succ k =>
        have hsub : pos f j + 2 * ((k + 1 : Nat) : Int) - pos f j = 2 * ((k + 1 : Nat) : Int) := by omega
        rw [hsub]
        simp only [show 2 * ((k + 1 : Nat) : Int) ≠ 0 by omega,
          show ¬(2 * ((k + 1 : Nat) : Int) < 2 * ((k + 1 : Nat) : Int)) by omega, ↓reduceIte]
        decide
    · intro d hd1 hd2
      have hcs := colState_at f (i := j) (z := pos f j + d) (by omega) (by omega)
      rw [hcs, hX]
      have hk0 : k ≠ 0 := by omega
      by_cases hd0 : d = 0
      · subst hd0; simp only [Int.add_zero, Int.sub_self, hk0, ↓reduceIte]; decide
      · simp only [show pos f j + d - pos f j ≠ 0 by omega,
          show pos f j + d - pos f j < 2 * (k : Int) by omega, ↓reduceIte]; decide
  cases hc : c i with
  | B =>
    have ⟨h1, h2⟩ := (hseam c i).1 hc
    have hw1 := (wall_wake_read c m z).1 h1 h2
    cases hc' : c' i with
    | B => rfl
    | X k' =>
      have ⟨h1', h2'⟩ := (hseam c' i).2 k' hc'
      rw [← hpos] at h1' h2'
      have hw2 := (wall_wake_read c' m z).2 h1' h2'
      rw [hw1, hw2] at hwake_eq; cases hwake_eq
  | X k =>
    have ⟨h1, h2⟩ := (hseam c i).2 k hc
    have hw1 := (wall_wake_read c m z).2 h1 h2
    cases hc' : c' i with
    | B =>
      have ⟨h1', h2'⟩ := (hseam c' i).1 hc'
      rw [← hpos] at h1' h2'
      have hw2 := (wall_wake_read c' m z).1 h1' h2'
      rw [hw1, hw2] at hwake_eq; cases hwake_eq
    | X k' =>
      have ⟨ht1, hf1⟩ := htop_X c i k hc
      have ⟨ht2, hf2⟩ := htop_X c' i k' hc'
      rw [← hpos] at ht2 hf2
      by_cases hlt : k < k'
      · have := hf2 (2 * (k : Int)) (by omega) (by omega)
        have heq := htop (2 * (k : Int))
        rw [ht1, this] at heq; cases heq
      · by_cases hgt : k' < k
        · have := hf1 (2 * (k' : Int)) (by omega) (by omega)
          have heq := htop (2 * (k' : Int))
          rw [this, ht2] at heq; cases heq
        · have hkk : k = k' := by omega
          subst hkk; rfl

/-- Helper: given `pos c i = pos c' i` and identical `wall`s, `c (i - 1) = c' (i - 1)`. -/
theorem sym_eq_of_wall_eq_left {c c' : Int → Sym} {m i : Int}
    (hw : ∀ a b, wall c m a b = wall c' m a b) (hpos : pos c i = pos c' i) :
    c (i - 1) = c' (i - 1) := by
  let z := pos c i
  have htop : ∀ d : Int,
      (colState c (z - d) == .X00 || colState c (z - d) == .J || colState c (z - d) == .T1) =
      (colState c' (z - d) == .X00 || colState c' (z - d) == .J || colState c' (z - d) == .T1) := by
    intro d
    rw [← wall_top_read c m (z - d), ← wall_top_read c' m (z - d), hw]
  have hwake : ∀ d : Int, wall c m (z - d - m + 1) (m - 2) = wall c' m (z - d - m + 1) (m - 2) :=
    fun d => hw _ _
  -- Check colState at z - 5: if f (i - 1) = X k, z - 5 is T1 (top = true); if f (i - 1) = B, z - 5 is NOT in {X00, J, T1}!
  have h5_X : ∀ (f : Int → Sym) (k : Nat), f (i - 1) = .X k →
      (colState f (pos f i - 5) == .X00 || colState f (pos f i - 5) == .J || colState f (pos f i - 5) == .T1) = true := by
    intro f k hX
    have hps := pos_succ f (i - 1)
    have hjm : i - 1 + 1 = i := by omega
    rw [hjm, hX] at hps; simp only [wid] at hps
    have hcs := colState_at f (i := i - 1) (z := pos f i - 5) (by omega) (by rw [hjm]; omega)
    rw [hcs, hX]
    have hsub : pos f i - 5 - pos f (i - 1) = 2 * (k : Int) + 1 := by omega
    rw [hsub]
    simp only [show 2 * (k : Int) + 1 ≠ 0 by omega,
      show ¬(2 * (k : Int) + 1 < 2 * (k : Int)) by omega,
      show 2 * (k : Int) + 1 ≠ 2 * (k : Int) by omega, ↓reduceIte]
    decide
  have h5_B : ∀ (f : Int → Sym), f (i - 1) = .B →
      (colState f (pos f i - 5) == .X00 || colState f (pos f i - 5) == .J || colState f (pos f i - 5) == .T1) = false := by
    intro f hB
    have hps := pos_succ f (i - 1)
    have hjm : i - 1 + 1 = i := by omega
    rw [hjm, hB] at hps; simp only [wid] at hps
    -- pos f (i - 1) = pos f i - 2, so pos f i - 3 = pos f (i - 1) - 1 is the seam before B, hence colState = B0b!
    have hps2 := pos_succ f (i - 2)
    have hjm2 : i - 2 + 1 = i - 1 := by omega
    rw [hjm2] at hps2
    have hcs3 := colState_at f (i := i - 2) (z := pos f i - 3)
      (by have := wid_ge_two (f (i - 2)); omega) (by rw [hjm2]; omega)
    rw [hjm2] at hcs3
    have hst3 : colState f (pos f i - 3) = .B0b := by
      rw [hcs3]
      cases hf : f (i - 2) with
      | B => rw [hf] at hps2; simp only [wid] at hps2; simp only [show pos f i - 3 - pos f (i - 2) ≠ 0 by omega, hB, ↓reduceIte]
      | X k2 =>
        rw [hf] at hps2; simp only [wid] at hps2
        simp only [show pos f i - 3 - pos f (i - 2) ≠ 0 by omega,
          show ¬(pos f i - 3 - pos f (i - 2) < 2 * (k2 : Int)) by omega,
          show pos f i - 3 - pos f (i - 2) ≠ 2 * (k2 : Int) by omega,
          show pos f i - 3 - pos f (i - 2) ≠ 2 * (k2 : Int) + 1 by omega,
          show pos f i - 3 - pos f (i - 2) ≠ 2 * (k2 : Int) + 2 by omega,
          show pos f i - 3 - pos f (i - 2) ≠ 2 * (k2 : Int) + 3 by omega,
          show pos f i - 3 - pos f (i - 2) ≠ 2 * (k2 : Int) + 4 by omega, hB, ↓reduceIte]
    have ha1 := colState_adj f (pos f i - 5)
    have ha2 := colState_adj f (pos f i - 4)
    rw [show pos f i - 4 + 1 = pos f i - 3 by omega, hst3] at ha2
    rw [show pos f i - 5 + 1 = pos f i - 4 by omega] at ha1
    revert ha1 ha2
    cases colState f (pos f i - 5) <;> cases colState f (pos f i - 4) <;> decide
  -- For X k, wake at pos f (i - 1) = pos f i - (6 + 2k) is true, while at pos f i - (6 + 2d) for 0 < d < k it is M→M/J (false)!
  have hwake_X : ∀ (f : Int → Sym) (k : Nat), f (i - 1) = .X k →
      wall f m (pos f i - (6 + 2 * (k : Int)) - m + 1) (m - 2) = true ∧
      ∀ k' : Nat, k' < k →
        wall f m (pos f i - (6 + 2 * (k' : Int)) - m + 1) (m - 2) = false := by
    intro f k hX
    have hps := pos_succ f (i - 1)
    have hjm : i - 1 + 1 = i := by omega
    rw [hjm, hX] at hps; simp only [wid] at hps
    have hp_eq : pos f i - (6 + 2 * (k : Int)) = pos f (i - 1) := by omega
    constructor
    · rw [hp_eq]
      have hps2 := pos_succ f (i - 2)
      have hjm2 : i - 2 + 1 = i - 1 := by omega
      rw [hjm2] at hps2
      have hcs_prev := colState_at f (i := i - 2) (z := pos f (i - 1) - 1)
        (by have := wid_ge_two (f (i - 2)); omega) (by rw [hjm2]; omega)
      have hcs_cur := colState_at f (i := i - 1) (z := pos f (i - 1))
        (by omega) (by have := pos_mono_step f (i - 1); omega)
      rw [hjm2] at hcs_prev
      have hp1 : colState f (pos f (i - 1) - 1) = .B1X := by
        rw [hcs_prev]
        cases hf : f (i - 2) with
        | B => rw [hf] at hps2; simp only [wid] at hps2; simp only [show pos f (i - 1) - 1 - pos f (i - 2) ≠ 0 by omega, hX, ↓reduceIte]
        | X k2 =>
          rw [hf] at hps2; simp only [wid] at hps2
          simp only [show pos f (i - 1) - 1 - pos f (i - 2) ≠ 0 by omega,
            show ¬(pos f (i - 1) - 1 - pos f (i - 2) < 2 * (k2 : Int)) by omega,
            show pos f (i - 1) - 1 - pos f (i - 2) ≠ 2 * (k2 : Int) by omega,
            show pos f (i - 1) - 1 - pos f (i - 2) ≠ 2 * (k2 : Int) + 1 by omega,
            show pos f (i - 1) - 1 - pos f (i - 2) ≠ 2 * (k2 : Int) + 2 by omega,
            show pos f (i - 1) - 1 - pos f (i - 2) ≠ 2 * (k2 : Int) + 3 by omega,
            show pos f (i - 1) - 1 - pos f (i - 2) ≠ 2 * (k2 : Int) + 4 by omega, hX, ↓reduceIte]
      have hc1 : colState f (pos f (i - 1)) = .X00 ∨ colState f (pos f (i - 1)) = .H := by
        rw [hcs_cur, hX]; simp only [Int.sub_self, ↓reduceIte]; cases k <;> simp
      exact (wall_wake_read f m (pos f (i - 1))).2 hp1 hc1
    · intro k' hk'
      let z' := pos f i - (6 + 2 * (k' : Int))
      have hz'_u : z' - pos f (i - 1) = 2 * ((k - k' : Nat) : Int) := by omega
      have hcs1 := colState_at f (i := i - 1) (z := z' - 1) (by omega) (by rw [hjm]; omega)
      have hcs2 := colState_at f (i := i - 1) (z := z') (by omega) (by rw [hjm]; omega)
      have hst1 : colState f (z' - 1) = .M := by
        rw [hcs1, hX]
        simp only [show z' - 1 - pos f (i - 1) ≠ 0 by omega,
          show z' - 1 - pos f (i - 1) < 2 * (k : Int) by omega, ↓reduceIte]
      have hst2 : colState f z' = .M ∨ colState f z' = .J := by
        rw [hcs2, hX]
        by_cases hk0 : k' = 0
        · right
          have hsub : z' - pos f (i - 1) = 2 * (k : Int) := by omega
          rw [hsub]
          simp only [show 2 * (k : Int) ≠ 0 by omega, show ¬(2 * (k : Int) < 2 * (k : Int)) by omega, ↓reduceIte]
        · left
          simp only [show z' - pos f (i - 1) ≠ 0 by omega,
            show z' - pos f (i - 1) < 2 * (k : Int) by omega, ↓reduceIte]
      -- Use markov5_read_start part 3 (M → M/J gives false!)
      change wall f m (z' - m + 1) (m - 2) = false
      unfold wall histBefore
      have hz_eq : z' - m + 1 + (m - 2) = z' - 1 := by omega
      simp only [show ¬(m ≤ m - 2 - 3) by omega, show m ≠ m - 2 - 2 by omega,
        show m ≠ m - 2 - 1 by omega, show m ≠ m - 2 by omega, show m ≠ m - 2 + 1 by omega, ↓reduceIte, hz_eq]
      have hmem : ∀ s1 s2, adj s1 s2 = true → s2 ∈ nextStates s1 := fun _ _ h => List.mem_of_elem_eq_true h
      have h1 : colState f (z' - 1 - 2) ∈ nextStates (colState f (z' - 1 - 3)) := by
        have := hmem _ _ (colState_adj f (z' - 1 - 3)); rwa [show z' - 1 - 3 + 1 = z' - 1 - 2 by omega] at this
      have h2 : colState f (z' - 1 - 1) ∈ nextStates (colState f (z' - 1 - 2)) := by
        have := hmem _ _ (colState_adj f (z' - 1 - 2)); rwa [show z' - 1 - 2 + 1 = z' - 1 - 1 by omega] at this
      have h3 : colState f (z' - 1) ∈ nextStates (colState f (z' - 1 - 1)) := by
        have := hmem _ _ (colState_adj f (z' - 1 - 1)); rwa [show z' - 1 - 1 + 1 = z' - 1 by omega] at this
      have h4 : colState f (z' - 1 + 1) ∈ nextStates (colState f (z' - 1)) := hmem _ _ (colState_adj f (z' - 1))
      have hm := (markov5_read_start (colState f (z' - 1 - 3)) (mem_allStates _) _ h1 _ h2 _ h3 _ h4).2.2
      rw [show z' - 1 + 1 = z' by omega] at hm ⊢
      exact hm hst1 hst2
  cases hc : c (i - 1) with
  | B =>
    cases hc' : c' (i - 1) with
    | B => rfl
    | X k' =>
      have h1 := h5_B c hc
      have h2 := h5_X c' k' hc'
      rw [← hpos] at h2
      have heq := htop 5
      rw [h1, h2] at heq; cases heq
  | X k =>
    cases hc' : c' (i - 1) with
    | B =>
      have h1 := h5_X c k hc
      have h2 := h5_B c' hc'
      rw [← hpos] at h2
      have heq := htop 5
      rw [h1, h2] at heq; cases heq
    | X k' =>
      have ⟨ht1, hf1⟩ := hwake_X c k hc
      have ⟨ht2, hf2⟩ := hwake_X c' k' hc'
      rw [← hpos] at ht2 hf2
      by_cases hlt : k < k'
      · have := hf2 k hlt
        have heq := hwake (6 + 2 * (k : Int))
        rw [ht1, this] at heq; cases heq
      · by_cases hgt : k' < k
        · have := hf1 k' hgt
          have heq := hwake (6 + 2 * (k' : Int))
          rw [this, ht2] at heq; cases heq
        · have hkk : k = k' := by omega
          subst hkk; rfl

/-- **Global Injectivity Theorem (`wall_injective`):**
    For ANY two bi-infinite sequences `c, c' : Int → Sym` and ANY lap `m : Int`,
    if `wall c m = wall c' m`, then `c = c'`. -/
theorem wall_injective {c c' : Int → Sym} {m : Int}
    (hw : ∀ a b, wall c m a b = wall c' m a b) : ∀ i : Int, c i = c' i := by
  have hpos_nat : ∀ n : Nat, pos c n = pos c' n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hsym := sym_eq_of_wall_eq_right hw ih
      have h1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [h1, pos_succ, pos_succ, ih, hsym]
  have hpos_neg : ∀ n : Nat, pos c (-(n : Int)) = pos c' (-(n : Int)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hsym := sym_eq_of_wall_eq_left hw ih
      have h1 : pos c (-(n : Int)) = pos c (-(n : Int) - 1) + wid (c (-(n : Int) - 1)) := by
        have := pos_succ c (-(n : Int) - 1); rwa [show -(n : Int) - 1 + 1 = -(n : Int) by omega] at this
      have h2 : pos c' (-(n : Int)) = pos c' (-(n : Int) - 1) + wid (c' (-(n : Int) - 1)) := by
        have := pos_succ c' (-(n : Int) - 1); rwa [show -(n : Int) - 1 + 1 = -(n : Int) by omega] at this
      have heq : -((n + 1 : Nat) : Int) = -(n : Int) - 1 := by omega
      rw [heq]; rw [hsym] at h1; omega
  intro i
  cases i with
  | ofNat n => exact sym_eq_of_wall_eq_right hw (hpos_nat n)
  | negSucc n =>
    have heq : Int.negSucc n = -(n : Int) - 1 := by omega
    rw [heq]
    exact sym_eq_of_wall_eq_left hw (hpos_neg n)

end InfiniteDataWalls

#print axioms InfiniteDataWalls.antRun_of_good
#print axioms InfiniteDataWalls.fin_word
#print axioms InfiniteDataWalls.v0_eq_v0Form
#print axioms InfiniteDataWalls.markov5_good
#print axioms InfiniteDataWalls.colVec_top
#print axioms InfiniteDataWalls.markov5_read_start
#print axioms InfiniteDataWalls.markov_orbit_good
#print axioms InfiniteDataWalls.colState_adj
#print axioms InfiniteDataWalls.lapv_eq_colVec
#print axioms InfiniteDataWalls.wall_white_exterior
#print axioms InfiniteDataWalls.wall_shift
#print axioms InfiniteDataWalls.wall_lap_good
#print axioms InfiniteDataWalls.antRun_segment
#print axioms InfiniteDataWalls.boardAtPiece_interior
#print axioms InfiniteDataWalls.wall_injective
