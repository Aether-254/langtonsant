import WallMemory
/-
Two endless families of walls that carry an arbitrary two-sided sequence of pieces, for ever.

WEST: `A = RRRRLRRRRLLLLRLLLLRL`, `B = LRRL`; a lap over the wall of a sequence leaves the wall of the
sequence with `A` and `B` exchanged, one row out and one column east.
EAST: `X = RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRL`, `B`; the same sequence, one row out, one column west.

The first part is a general theorem about any two pieces (`Fam`) that pass a finite check (`Fam.Ok`).
A "lap" is one pass along a wall that is infinite in both directions; nothing here gives a finite start.
Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
namespace DataWalls
open Langton WallMemory

/-- Two pieces and the numbers needed for the finite check. -/
structure Fam where
  /-- the turns of the pieces `false` and `true` -/
  P : Bool → List Bool
  /-- are the two pieces exchanged on odd laps? -/
  ex : Bool
  /-- squares of wall per piece -/
  w : Bool → Int
  /-- a lower bound for `w` -/
  m : Int
  /-- the ant runs in direction `(D, 0)`, `D = 1` or `D = -1` -/
  D : Int
  /-- every lap moves the wall by `(t, h)` -/
  t : Int
  h : Int
  /-- heading at the start of a piece -/
  dx : Int
  dy : Int
  /-- a piece that starts at the origin stays in columns `ul ≤ D * x ≤ uh` and rows `yl ≤ y ≤ yh` -/
  ul : Int
  uh : Int
  yl : Int
  yh : Int
  /-- number of laps that can meet at one square -/
  N : Nat
  /-- pieces that matter for a square of piece 0: from `-p` to `q` -/
  p : Nat
  q : Nat

theorem isum_shift (f : Int → Int) (i0 : Int) : ∀ i, isum f (i0 + i) = isum f i0 + isum (fun i => f (i0 + i)) i := by
  have a : ∀ n : Nat, isum f (i0 + n) = isum f i0 + isum (fun i => f (i0 + i)) n := by
    intro n; induction n with
    | zero => simp [isum_zero]
    | succ n ih =>
      have h1 := isum_succ f (i0 + n); have h2 := isum_succ (fun i => f (i0 + i)) n
      rw [show i0 + ((n + 1 : Nat) : Int) = i0 + n + 1 by omega, show ((n + 1 : Nat) : Int) = n + 1 by omega]
      omega
  have b : ∀ n : Nat, isum f (i0 + -(n : Int)) = isum f i0 + isum (fun i => f (i0 + i)) (-(n : Int)) := by
    intro n; induction n with
    | zero => simp [isum_zero]
    | succ n ih =>
      have h1 := isum_succ f (i0 + -((n + 1 : Nat) : Int))
      have h2 := isum_succ (fun i => f (i0 + i)) (-((n + 1 : Nat) : Int))
      rw [show i0 + -((n + 1 : Nat) : Int) + 1 = i0 + -(n : Int) by omega] at h1
      rw [show -((n + 1 : Nat) : Int) + 1 = -(n : Int) by omega] at h2
      omega
  intro i
  by_cases h : 0 ≤ i
  · have := a i.toNat; rwa [show (i.toNat : Int) = i by omega] at this
  · have := b (-i).toNat; rwa [show -((-i).toNat : Int) = i by omega] at this
theorem isum_wide {f : Int → Int} {m : Int} (hf : ∀ i, m ≤ f i) (i : Int) : ∀ n : Nat, isum f i + m * n ≤ isum f (i + n)
  | 0 => by simp
  | n + 1 => by
    have h1 := isum_wide hf i n; have h2 := isum_succ f (i + n); have h3 := hf (i + n)
    rw [show i + ((n + 1 : Nat) : Int) = i + n + 1 by omega, show ((n + 1 : Nat) : Int) = n + 1 by omega,
      Int.mul_add]; omega
theorem odd_plus (a b : Int) : odd (a + b) = (odd a).xor (odd b) := by
  unfold odd
  rcases Int.emod_two_eq a with h | h <;> rcases Int.emod_two_eq b with g | g <;>
    simp [h, g, Int.add_emod]

theorem getD_left (l r : List Bool) (n : Nat) (h : n < l.length) : (l ++ r).getD n R = l.getD n R := by
  simp [List.getD, List.getElem?_append_left h]
theorem getD_right (l r : List Bool) (n : Nat) (h : l.length ≤ n) : (l ++ r).getD n R = r.getD (n - l.length) R := by
  simp [List.getD, List.getElem?_append_right h]

/-- translation of a state by `(u, v)` -/
def mv (u v : Int) (s : State) : State :=
  { black := fun a b => s.black (a - u) (b - v), x := s.x + u, y := s.y + v, dx := s.dx, dy := s.dy }
theorem mv_step (u v s) : step (mv u v s) = mv u v (step s) := by
  have e1 : s.x + u - u = s.x := by omega
  have e2 : s.y + v - v = s.y := by omega
  simp only [step, mv, e1, e2, State.mk.injEq, and_true]
  refine ⟨?_, by omega, by omega⟩
  funext a b
  by_cases h : a = s.x + u ∧ b = s.y + v
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]
theorem mv_run (u v) : ∀ n s, run n (mv u v s) = mv u v (run n s)
  | 0, _ => rfl
  | n + 1, s => by rw [run, mv_step, mv_run u v n]; rfl

namespace Fam
variable (F : Fam)

/-- turns at `(a, b)` made by piece `t` that starts at the origin -/
def v0 (t : Bool) (a b : Int) : List Bool := vl (ev (F.P t) 0 0 F.dx F.dy) a b
/-- the pieces of lap `k` over the wall of `c` -/
def sq (c : Int → Bool) (k i : Int) : Bool := (c i).xor (F.ex && odd k)
def pos (c : Int → Bool) (i : Int) : Int := isum (fun i => F.w (c i)) i
/-- column in which piece `i` starts on lap `k` -/
def X (c : Int → Bool) (k i : Int) : Int := F.D * F.pos c i + F.t * k
/-- turns at `(a, b)` made by piece `i` on lap `k` -/
def vis (c : Int → Bool) (k i a b : Int) : List Bool := F.v0 (F.sq c k i) (a - F.X c k i) (b - F.h * k)
/-- the sequence seen from piece `i0` on lap `m` -/
def tr (c : Int → Bool) (m i0 : Int) : Int → Bool := fun i => F.sq c m (i0 + i)

/-! ### The finite check -/
def bits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bits n).flatMap fun l => [false :: l, true :: l]
def win (l : List Bool) (j : Int) : Bool := l.getD (j + F.p).toNat false
def loc (d : Int → Bool) (u v j : Int) : List Bool :=
  cat (fun i => F.vis d j i (F.D * u) v) (-F.p) (F.p + (F.q + 1))
def chk (l : List Bool) (u v : Nat) : Bool := good false (cat (F.loc (F.win l) u (F.yh - v)) 0 F.N)

structure Ok : Prop where
  hD : F.D = 1 ∨ F.D = -1
  hh : 0 < F.h
  hm : 0 < F.m
  hw : ∀ t, F.m ≤ F.w t
  hex : F.ex = true → F.w true = F.w false
  hfin : ∀ t, fin (F.P t) 0 0 F.dx F.dy = (F.D * F.w t, 0, F.dx, F.dy)
  hne : ∀ t, F.P t ≠ []
  hbnd : ∀ t, ∀ e ∈ ev (F.P t) 0 0 F.dx F.dy, (F.ul ≤ F.D * e.1 ∧ F.D * e.1 ≤ F.uh) ∧ F.yl ≤ e.2.1 ∧ e.2.1 ≤ F.yh
  hN : F.yh - F.yl < F.h * F.N
  hp : ∀ j < F.N, F.D * F.t * j + F.uh < F.m * (F.p + 1)
  hq : ∀ j < F.N, -(F.D * F.t * j) - F.ul - 1 < F.m * F.q
  hchk : ∀ l ∈ bits (F.p + (F.q + 1)), ∀ u < (F.w (F.win l 0)).toNat, ∀ v < F.h.toNat, F.chk l u v = true
variable {F} (O : F.Ok)
include O

theorem DD : F.D * F.D = 1 := by rcases O.hD with h | h <;> simp [h]
theorem DDx (x : Int) : F.D * (F.D * x) = x := by rw [← Int.mul_assoc, DD O, Int.one_mul]
theorem w_sq (c k i) : F.w (F.sq c k i) = F.w (c i) := by
  unfold sq
  cases h : F.ex
  · simp
  · have := O.hex h; cases c i <;> cases odd k <;> simp [this]
theorem v0_bnd {t a b} (h : F.v0 t a b ≠ []) : (F.ul ≤ F.D * a ∧ F.D * a ≤ F.uh) ∧ F.yl ≤ b ∧ b ≤ F.yh := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  simp only [v0, vl, List.mem_filterMap] at hx
  obtain ⟨e, h1, h2⟩ := hx
  have := O.hbnd t e h1
  by_cases h3 : e.1 = a ∧ e.2.1 = b
  · obtain ⟨rfl, rfl⟩ := h3; exact this
  · simp [h3] at h2
theorem w_pos (c : Int → Bool) (i : Int) : 1 ≤ F.w (c i) := by have := O.hw (c i); have := O.hm; omega
omit O in
theorem pos_zero (c) : F.pos c 0 = 0 := rfl
omit O in
theorem pos_succ (c i) : F.pos c (i + 1) = F.pos c i + F.w (c i) := isum_succ _ _
theorem pos_mono (c) {i j : Int} (h : i ≤ j) : F.pos c i + (j - i) ≤ F.pos c j := isum_mono (w_pos O c) h
omit O in
theorem X_succ (c k i) : F.X c k (i + 1) = F.X c k i + F.D * F.w (c i) := by
  simp only [X, pos_succ, Int.mul_add]; omega
theorem vis_bnd {c k i a b} (h : F.vis c k i a b ≠ []) :
    (F.pos c i + F.ul ≤ F.D * (a - F.t * k) ∧ F.D * (a - F.t * k) ≤ F.pos c i + F.uh) ∧
      F.h * k + F.yl ≤ b ∧ b ≤ F.h * k + F.yh := by
  have := v0_bnd O h
  rw [show a - F.X c k i = (a - F.t * k) - F.D * F.pos c i by simp only [X]; omega, Int.mul_sub, DDx O] at this
  omega
omit O in
def lo (F : Fam) (k a : Int) : Int := -((a - F.t * k).natAbs + F.ul.natAbs + F.uh.natAbs + 2 : Nat)
omit O in
def hi (F : Fam) (k a : Int) : Int := ((a - F.t * k).natAbs + F.ul.natAbs + F.uh.natAbs + 2 : Nat)
omit O in
theorem lo_hi (k a) : F.lo k a ≤ F.hi k a := by simp only [lo, hi]; omega
theorem vis_rng {c k i a b} (h : F.vis c k i a b ≠ []) : F.lo k a ≤ i ∧ i < F.hi k a := by
  have h1 := (vis_bnd O h).1
  have h0 := pos_zero (F := F) c
  have h2 : (F.D * (a - F.t * k)).natAbs = (a - F.t * k).natAbs := by
    rcases O.hD with h | h <;> simp [h]
  constructor
  · apply Classical.byContradiction; intro g
    have := pos_mono O c (show i ≤ 0 by simp only [lo] at g; omega)
    simp only [lo] at g; omega
  · apply Classical.byContradiction; intro g
    have := pos_mono O c (show 0 ≤ i by simp only [hi] at g; omega)
    simp only [hi] at g; omega

/-! ### Boards -/
omit O in
/-- all turns at `(a, b)` on lap `k`, in order -/
def lapv (F : Fam) (c : Int → Bool) (k a b : Int) : List Bool :=
  cat (fun i => F.vis c k i a b) (F.lo k a) (F.hi k a - F.lo k a).toNat
omit O in
/-- the first lap that can reach row `b` -/
def k0 (F : Fam) (b : Int) : Int := -((F.yh - b) / F.h)
omit O in
/-- **The wall before lap `k`**: start white everywhere, apply all turns of all laps before `k`.
Only laps from `k0 b` on reach row `b`, so this is a finite computation at every square. -/
def wall (F : Fam) (c : Int → Bool) (k a b : Int) : Bool :=
  par false (cat (fun k' => F.lapv c k' a b) (F.k0 b) (k - F.k0 b).toNat)

/-- any range that contains the support gives the same word -/
theorem lapv_any (c k a b) (l : Int) (n : Nat) (h : ∀ i, F.vis c k i a b ≠ [] → l ≤ i ∧ i < l + n) :
    F.lapv c k a b = cat (fun i => F.vis c k i a b) l n := by
  have hl := lo_hi (F := F) k a
  let L := min l (F.lo k a)
  let M := (max (l + n) (F.hi k a) - L).toNat
  have s1 := cat_sub (f := fun i => F.vis c k i a b) (lo := L) (n := M) (lo' := F.lo k a)
    (n' := (F.hi k a - F.lo k a).toNat) (by omega) (by omega) (fun j hj => by have := vis_rng O hj; omega)
  have s2 := cat_sub (f := fun i => F.vis c k i a b) (lo := L) (n := M) (lo' := l) (n' := n) (by omega) (by omega) h
  rw [lapv, ← s1, s2]
theorem k0_spec (b) : F.h * F.k0 b + F.yh - F.h < b ∧ b ≤ F.h * F.k0 b + F.yh := by
  have h := O.hh
  have h1 := Int.mul_ediv_add_emod (F.yh - b) F.h
  have h2 := Int.emod_nonneg (F.yh - b) (show F.h ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (F.yh - b) h
  rw [k0, Int.mul_neg]; omega
theorem h_lt {k k' : Int} (h : F.h * k < F.h * k') : k < k' := Int.lt_of_mul_lt_mul_left h (Int.le_of_lt O.hh)
theorem lapv_rng {c k a b} (h : F.lapv c k a b ≠ []) : F.k0 b ≤ k ∧ k < F.k0 b + F.N := by
  apply Classical.byContradiction; intro hk
  apply h; apply cat_nil; intro j _ _
  apply Classical.byContradiction; intro hj
  have h1 := (vis_bnd O hj).2; have h2 := k0_spec O b; have h3 := O.hN
  apply hk; constructor
  · have := h_lt O (k := F.k0 b) (k' := k + 1) (by rw [Int.mul_add]; omega); omega
  · exact h_lt O (by rw [Int.mul_add]; omega)

/-! ### Everything can be seen from piece `i0` of lap `m` -/
theorem pos_tr (c m i0 i) : F.pos (F.tr c m i0) i = F.pos c (i0 + i) - F.pos c i0 := by
  have h := isum_shift (fun i => F.w (c i)) i0 i
  have h1 : (fun i => F.w (F.tr c m i0 i)) = fun i => F.w (c (i0 + i)) := by funext i; exact w_sq O c m (i0 + i)
  rw [pos, h1, pos, pos, h]; omega
theorem X_tr (c m i0 k i) : F.X c (m + k) (i0 + i) = F.X c m i0 + F.X (F.tr c m i0) k i := by
  rw [X, X, X, pos_tr O, Int.mul_sub, Int.mul_add]; omega
omit O in
theorem sq_tr (c m i0 k i) : F.sq (F.tr c m i0) k i = F.sq c (m + k) (i0 + i) := by
  simp only [sq, tr, odd_plus]; cases F.ex <;> simp
theorem vis_tr (c m i0 k i a b) :
    F.vis c (m + k) (i0 + i) a b = F.vis (F.tr c m i0) k i (a - F.X c m i0) (b - F.h * m) := by
  rw [vis, vis, sq_tr, X_tr O, Int.mul_add]; congr 1 <;> omega
theorem lapv_tr (c m i0 k a b) :
    F.lapv c (m + k) a b = F.lapv (F.tr c m i0) k (a - F.X c m i0) (b - F.h * m) := by
  have hl := lo_hi (F := F) k (a - F.X c m i0)
  rw [lapv_any O c (m + k) a b (i0 + F.lo k (a - F.X c m i0))
    (F.hi k (a - F.X c m i0) - F.lo k (a - F.X c m i0)).toNat]
  · apply cat_congr; intro j _; rw [← vis_tr O, Int.add_assoc]
  · intro i hi
    have := vis_tr O c m i0 k (i - i0) a b
    rw [show i0 + (i - i0) = i by omega] at this
    rw [this] at hi; have := vis_rng O hi; omega
theorem k0_shift (b m) : F.k0 (b - F.h * m) = F.k0 b - m := by
  have h1 := k0_spec O b; have h2 := k0_spec O (b - F.h * m)
  have a := h_lt O (k := F.k0 (b - F.h * m) + m) (k' := F.k0 b + 1) (by simp only [Int.mul_add]; omega)
  have b := h_lt O (k := F.k0 b) (k' := F.k0 (b - F.h * m) + m + 1) (by simp only [Int.mul_add]; omega)
  omega
theorem wall_tr (c m i0 k a b) :
    F.wall c (m + k) a b = F.wall (F.tr c m i0) k (a - F.X c m i0) (b - F.h * m) := by
  rw [wall, wall, k0_shift O, show (m + k - F.k0 b).toNat = (k - (F.k0 b - m)).toNat by omega]
  congr 1; apply cat_congr; intro j _
  rw [← lapv_tr O]; congr 1; omega

/-! ### From the check to all squares -/
omit O in
theorem bits_mem (d : Int → Bool) : ∀ (n : Nat) (l : Int), ∃ L ∈ bits n, ∀ j : Nat, j < n → L.getD j false = d (l + j)
  | 0, _ => ⟨[], by simp [bits], fun j h => by omega⟩
  | n + 1, l => by
    obtain ⟨L, h1, h2⟩ := bits_mem d n (l + 1)
    refine ⟨d l :: L, ?_, ?_⟩
    · simp only [bits, List.mem_flatMap]; exact ⟨L, h1, by cases d l <;> simp⟩
    · intro j hj
      cases j with
      | zero => simp
      | succ j =>
        have := h2 j (by omega)
        simp only [List.getD_cons_succ]; rw [this]; congr 1; omega
omit O in
theorem win_mem (F : Fam) (d : Int → Bool) : ∃ l ∈ bits (F.p + (F.q + 1)), ∀ j : Int, -F.p ≤ j → j ≤ F.q → F.win l j = d j := by
  obtain ⟨L, h1, h2⟩ := bits_mem d (F.p + (F.q + 1)) (-F.p)
  refine ⟨L, h1, fun j a b => ?_⟩
  rw [win, h2 _ (by omega)]; congr 1; omega
omit O in
theorem loc_congr {d d' : Int → Bool} (h : ∀ j : Int, -F.p ≤ j → j ≤ F.q → d j = d' j) (u v j) :
    F.loc d u v j = F.loc d' u v j := by
  apply cat_congr; intro n hn
  have hp : F.pos d (-F.p + n) = F.pos d' (-F.p + n) :=
    isum_congr fun j hj => by show F.w (d j) = F.w (d' j); rw [h j (by omega) (by omega)]
  simp only [vis, X, sq, hp, h (-F.p + n) (by omega) (by omega)]
/-- squares of piece 0 only see the pieces from `-p` to `q` -/
theorem lapv_loc (d : Int → Bool) (u v : Int) (j : Nat) (hj : j < F.N) (h0 : 0 ≤ u) (h1 : u < F.w (d 0)) :
    F.lapv d j (F.D * u) v = F.loc d u v j := by
  apply lapv_any O
  intro i hi
  have hb := (vis_bnd O hi).1
  rw [Int.mul_sub, DDx O, ← Int.mul_assoc] at hb
  have hp := O.hp j hj; have hq := O.hq j hj
  have p0 := pos_zero (F := F) d
  have p1 := pos_succ (F := F) d 0
  constructor
  · apply Classical.byContradiction; intro g
    have a := isum_wide (f := fun i => F.w (d i)) (fun i => O.hw (d i)) (-(F.p + 1 : Int)) (F.p + 1)
    have b := pos_mono O d (show i ≤ -(F.p + 1 : Int) by omega)
    rw [show -(F.p + 1 : Int) + ((F.p + 1 : Nat) : Int) = 0 by omega] at a
    simp only [pos] at *; rw [show ((F.p + 1 : Nat) : Int) = F.p + 1 by omega] at a; omega
  · apply Classical.byContradiction; intro g
    have a := isum_wide (f := fun i => F.w (d i)) (fun i => O.hw (d i)) 1 F.q
    have b := pos_mono O d (show 1 + (F.q : Int) ≤ i by omega)
    simp only [pos] at *; rw [Int.zero_add] at p1; omega
theorem block_of (c) (k a : Int) : ∃ i, F.pos c i ≤ F.D * (a - F.t * k) ∧ F.D * (a - F.t * k) < F.pos c (i + 1) :=
  locate (w_pos O c) _
theorem good_N (c) (a b : Int) : good false (cat (fun k => F.lapv c k a b) (F.k0 b) F.N) = true := by
  obtain ⟨i, h1, h2⟩ := block_of O c (F.k0 b) a
  have e := pos_succ (F := F) c i
  have hk := k0_spec O b
  let d := F.tr c (F.k0 b) i
  obtain ⟨l, hl, hd⟩ := win_mem F d
  have h0 : F.w (F.win l 0) = F.w (c i) := by
    rw [hd 0 (by omega) (by omega)]; show F.w (F.sq c (F.k0 b) (i + 0)) = _
    rw [Int.add_zero, w_sq O]
  let u := F.D * (a - F.t * F.k0 b) - F.pos c i
  have hu : a - F.X c (F.k0 b) i = F.D * u := by simp only [u, X, Int.mul_sub, DDx O]; omega
  have h := O.hchk l hl u.toNat (by omega) (F.yh - (b - F.h * F.k0 b)).toNat (by omega)
  rw [chk, show (u.toNat : Int) = u by omega,
    show F.yh - ((F.yh - (b - F.h * F.k0 b)).toNat : Int) = b - F.h * F.k0 b by omega] at h
  rw [← h]; congr 1
  apply cat_congr; intro j hj
  rw [lapv_tr O c (F.k0 b) i, hu, Int.zero_add, loc_congr hd]
  apply lapv_loc O _ _ _ _ hj (by omega)
  show u < F.w (F.sq c (F.k0 b) (i + 0))
  rw [Int.add_zero, w_sq O]; omega
theorem good_all (c) (a b : Int) (n : Nat) : good false (cat (fun k => F.lapv c k a b) (F.k0 b) n) = true := by
  have h := good_N O c a b
  by_cases hn : n ≤ F.N
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm, cat_add, good_append, Bool.and_eq_true] at h; exact h.1
  · rw [cat_sub (lo' := F.k0 b) (n' := F.N) (by omega) (by omega) (fun j hj => by have := lapv_rng O hj; omega)]
    exact h
theorem wall_good (c k a b) : good (F.wall c k a b) (F.lapv c k a b) = true := by
  by_cases hk : F.k0 b ≤ k
  · have h := good_all O c a b ((k - F.k0 b).toNat + 1)
    rw [cat, good_append, Bool.and_eq_true, show F.k0 b + ((k - F.k0 b).toNat : Int) = k by omega] at h
    exact h.2
  · rw [show F.lapv c k a b = [] from Classical.byContradiction fun h => hk (lapv_rng O h).1]; rfl
theorem wall_succ (c k a b) : F.wall c (k + 1) a b = par (F.wall c k a b) (F.lapv c k a b) := by
  by_cases hk : F.k0 b ≤ k
  · rw [wall, show (k + 1 - F.k0 b).toNat = (k - F.k0 b).toNat + 1 by omega, cat, par_append,
      show F.k0 b + ((k - F.k0 b).toNat : Int) = k by omega]; rfl
  · rw [show F.lapv c k a b = [] from Classical.byContradiction fun h => hk (lapv_rng O h).1,
      wall, wall, show (k + 1 - F.k0 b).toNat = 0 by omega, show (k - F.k0 b).toNat = 0 by omega]; rfl
/-- rows above the last lap are white -/
theorem wall_white (c k a b) (h : F.h * (k - 1) + F.yh < b) : F.wall c k a b = false := by
  have h1 := k0_spec O b
  have := h_lt O (k := k - 1) (k' := F.k0 b) (by omega)
  rw [wall, show (k - F.k0 b).toNat = 0 by omega]; rfl

/-! ### The ant at the start of piece `i` on lap `k` -/
omit O in
def part (F : Fam) (c : Int → Bool) (k i a b : Int) : List Bool :=
  cat (fun j => F.vis c k j a b) (F.lo k a) (i - F.lo k a).toNat
omit O in
def S (F : Fam) (c : Int → Bool) (k i : Int) : State :=
  { black := fun a b => par (F.wall c k a b) (F.part c k i a b), x := F.X c k i, y := F.h * k, dx := F.dx, dy := F.dy }
omit O in
/-- the turns of piece `i` on lap `k` -/
def wd (F : Fam) (c : Int → Bool) (k i : Int) : List Bool := F.P (F.sq c k i)
theorem part_succ (c k i a b) : F.part c k (i + 1) a b = F.part c k i a b ++ F.vis c k i a b := by
  by_cases h : F.lo k a ≤ i
  · rw [part, show (i + 1 - F.lo k a).toNat = (i - F.lo k a).toNat + 1 by omega, cat,
      show F.lo k a + ((i - F.lo k a).toNat : Int) = i by omega]; rfl
  · rw [show F.vis c k i a b = [] from Classical.byContradiction fun g => h (vis_rng O g).1,
      part, part, show (i + 1 - F.lo k a).toNat = 0 by omega, show (i - F.lo k a).toNat = 0 by omega]; rfl
omit O in
theorem part_lo {c k i a b} (h : i ≤ F.lo k a) : F.part c k i a b = [] := by
  rw [part, show (i - F.lo k a).toNat = 0 by omega]; rfl
theorem part_hi {c k i a b} (h : F.hi k a ≤ i) : F.part c k i a b = F.lapv c k a b := by
  have := lo_hi (F := F) k a
  exact cat_sub (by omega) (by omega) (fun j hj => by have := vis_rng O hj; omega)
omit O in
theorem S_vis (c k i a b) : vl (evS (F.wd c k i) (F.S c k i)) a b = F.vis c k i a b := by
  have h := ev_shift (F.wd c k i) 0 0 F.dx F.dy (F.X c k i) (F.h * k)
  rw [Int.zero_add, Int.zero_add] at h
  have h' : evS (F.wd c k i) (F.S c k i) = _ := h
  rw [h', vl_shift]; rfl
theorem S_foll (c k i) : foll (F.wd c k i) (F.S c k i) := by
  apply foll_of_good; intro a b
  rw [S_vis]
  have h := wall_good O c k a b
  have h1 : F.lapv c k a b = F.part c k (max (i + 1) (F.hi k a)) a b := (part_hi O (by omega)).symm
  have h2 : ∀ n : Nat, ∃ l, F.part c k (i + 1 + n) a b = F.part c k (i + 1) a b ++ l := by
    intro n; induction n with
    | zero => exact ⟨[], by simp⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨l ++ F.vis c k (i + 1 + n) a b, by
        rw [show i + 1 + ((n + 1 : Nat) : Int) = i + 1 + n + 1 by omega, part_succ O, hl, List.append_assoc]⟩
  obtain ⟨l, hl⟩ := h2 (max (i + 1) (F.hi k a) - (i + 1)).toNat
  rw [show i + 1 + ((max (i + 1) (F.hi k a) - (i + 1)).toNat : Int) = max (i + 1) (F.hi k a) by omega] at hl
  rw [h1, hl, part_succ O, good_append, good_append, Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1.2
theorem S_run (c k i) : run (F.wd c k i).length (F.S c k i) = F.S c k (i + 1) := by
  obtain ⟨h1, h2⟩ := good_of_foll _ _ (S_foll O c k i)
  have h := fin_shift (F.wd c k i) 0 0 F.dx F.dy (F.X c k i) (F.h * k)
  rw [Int.zero_add, Int.zero_add, wd, O.hfin, w_sq O] at h
  have h3 : finS (F.wd c k i) (F.S c k i) = _ := h
  rw [h3] at h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨hx, hy, hdx, hdy⟩ := h2
  have hb : (run (F.wd c k i).length (F.S c k i)).black = (F.S c k (i + 1)).black := by
    funext a b
    rw [(h1 a b).2, S_vis]
    simp only [S]; rw [part_succ O, par_append]
  have := X_succ (F := F) c k i
  generalize run (F.wd c k i).length (F.S c k i) = z at *
  cases z; simp only [S] at *; simp only [State.mk.injEq]
  exact ⟨hb, by omega, by omega, hdx, hdy⟩

/-! ### The two-sided orbit of a lap -/
omit O in
def len (F : Fam) (c : Int → Bool) (k i : Int) : Int := (F.wd c k i).length
omit O in
/-- time at which piece `i` starts on lap `k`; piece 0 starts at time 0 -/
def time (F : Fam) (c : Int → Bool) (k i : Int) : Int := isum (F.len c k) i
theorem len_pos (c k) : ∀ i, 1 ≤ F.len c k i := by
  intro i; have := List.length_pos_iff.2 (O.hne (F.sq c k i)); unfold len wd; omega
omit O in
open Classical in
/-- the piece in which time `s` of lap `k` lies -/
noncomputable def blk (F : Fam) (c : Int → Bool) (k s : Int) : Int :=
  if h : ∃ i, F.time c k i ≤ s ∧ s < F.time c k (i + 1) then Classical.choose h else 0
theorem blk_spec (c k s) : F.time c k (F.blk c k s) ≤ s ∧ s < F.time c k (F.blk c k s + 1) := by
  have h : ∃ i, F.time c k i ≤ s ∧ s < F.time c k (i + 1) := locate (len_pos O c k) s
  rw [blk, dite_eq_left h]; exact Classical.choose_spec h
theorem blk_eq {c k s i} (h1 : F.time c k i ≤ s) (h2 : s < F.time c k (i + 1)) : F.blk c k s = i :=
  locate_unique (len_pos O c k) (blk_spec O c k s).1 (blk_spec O c k s).2 h1 h2
omit O in
/-- state of the ant at time `s` of lap `k` -/
noncomputable def orbit (F : Fam) (c : Int → Bool) (k s : Int) : State :=
  run (s - F.time c k (F.blk c k s)).toNat (F.S c k (F.blk c k s))
omit O in
/-- the turn the ant makes at time `s` of lap `k` -/
noncomputable def trn (F : Fam) (c : Int → Bool) (k s : Int) : Bool :=
  (F.orbit c k s).black (F.orbit c k s).x (F.orbit c k s).y
omit O in
theorem time_succ (c k i) : F.time c k (i + 1) = F.time c k i + F.len c k i := isum_succ _ _
theorem time_mono (c k) {i j : Int} (h : i ≤ j) : F.time c k i + (j - i) ≤ F.time c k j := isum_mono (len_pos O c k) h
theorem orbit_at (c k i) (n : Nat) (h : (n : Int) < F.len c k i) :
    F.orbit c k (F.time c k i + n) = run n (F.S c k i) := by
  have := time_succ (F := F) c k i
  rw [orbit, blk_eq O (i := i) (by omega) (by omega)]; congr 1; omega
theorem orbit_start (c k i) : F.orbit c k (F.time c k i) = F.S c k i := by
  have := orbit_at O c k i 0 (by have := len_pos O c k i; omega)
  rwa [show F.time c k i + ((0 : Nat) : Int) = F.time c k i by omega] at this
theorem orbit_split (c k s) : ∃ (i : Int) (n : Nat), s = F.time c k i + n ∧ (n : Int) < F.len c k i :=
  ⟨F.blk c k s, (s - F.time c k (F.blk c k s)).toNat, by have := blk_spec O c k s; omega, by
    have := blk_spec O c k s; have := time_succ (F := F) c k (F.blk c k s); omega⟩
theorem orbit_step (c k s) : F.orbit c k (s + 1) = step (F.orbit c k s) := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split O c k s
  have h : step (F.orbit c k (F.time c k i + n)) = run (n + 1) (F.S c k i) := by
    rw [orbit_at O c k i n hn, run_add]; rfl
  rw [h]
  by_cases h1 : ((n + 1 : Nat) : Int) < F.len c k i
  · rw [show F.time c k i + (n : Int) + 1 = F.time c k i + ((n + 1 : Nat) : Int) by omega, orbit_at O c k i _ h1]
  · have h2 : n + 1 = (F.wd c k i).length := by simp only [len] at hn h1; omega
    have h3 := time_succ (F := F) c k i
    rw [show F.time c k i + (n : Int) + 1 = F.time c k (i + 1) by omega, orbit_start O, h2, S_run O]
theorem orbit_turn (c k i) (n : Nat) (h : n < (F.wd c k i).length) :
    F.trn c k (F.time c k i + n) = (F.wd c k i).getD n R := by
  rw [trn, orbit_at O c k i n (by simp only [len]; omega)]; exact foll_get _ _ _ (S_foll O c k i) h
theorem orbit_black (c k i a b) (n : Nat) (h : (n : Int) < F.len c k i) (hv : F.vis c k i a b = []) :
    (F.orbit c k (F.time c k i + n)).black a b = par (F.wall c k a b) (F.part c k i a b) := by
  rw [orbit_at O c k i n h, untouched _ _ _ a b (S_foll O c k i) (by simp only [len] at h; omega) (by rw [S_vis]; exact hv)]
  rfl
theorem orbit_early (c k a b s) (h : s < F.time c k (F.lo k a)) : (F.orbit c k s).black a b = F.wall c k a b := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split O c k s
  have hi : i < F.lo k a := Classical.byContradiction fun g => by
    have := time_mono O c k (show F.lo k a ≤ i by omega); omega
  rw [orbit_black O c k i a b n hn (Classical.byContradiction fun g => by have := vis_rng O g; omega),
    part_lo (by omega)]; rfl
theorem orbit_late (c k a b s) (h : F.time c k (F.hi k a) ≤ s) : (F.orbit c k s).black a b = F.wall c (k + 1) a b := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split O c k s
  have hi' : F.hi k a ≤ i := Classical.byContradiction fun g => by
    have := time_mono O c k (show i + 1 ≤ F.hi k a by omega); have := time_succ (F := F) c k i; omega
  rw [orbit_black O c k i a b n hn (Classical.byContradiction fun g => by have := vis_rng O g; omega),
    part_hi O (by omega), wall_succ O]

/-! ### Exact shift -/
omit O in
theorem wd_tr (c m i0 k i) : F.wd (F.tr c m i0) k i = F.wd c (m + k) (i0 + i) := by rw [wd, wd, sq_tr]
omit O in
theorem time_tr (c m i0 k i) : F.time c (m + k) (i0 + i) = F.time c (m + k) i0 + F.time (F.tr c m i0) k i := by
  rw [time, isum_shift]; congr 1
  rw [time]; congr 1; funext i; rw [len, len, wd_tr]
theorem S_tr (c m i0 k i) : F.S c (m + k) (i0 + i) = mv (F.X c m i0) (F.h * m) (F.S (F.tr c m i0) k i) := by
  simp only [S, mv, wall_tr O c m i0, State.mk.injEq, and_true]
  refine ⟨?_, by rw [X_tr O]; omega, by rw [Int.mul_add]; omega⟩
  funext a b; congr 1
  let M := (i - min i (F.lo k (a - F.X c m i0))).toNat
  let l := min (i0 + i) (min (F.lo (m + k) a) (i0 + F.lo k (a - F.X c m i0)))
  -- both sides as one long range that ends before piece `i0 + i`
  have key : ∀ (c : Int → Bool) (k i a b l : Int), l ≤ F.lo k a → l ≤ i →
      F.part c k i a b = cat (fun j => F.vis c k j a b) l (i - l).toNat := by
    intro c k i a b l h1 h2
    by_cases h : F.lo k a ≤ i
    · rw [show (i - l).toNat = (F.lo k a - l).toNat + (i - F.lo k a).toNat by omega, cat_add,
        cat_nil fun j _ _ => Classical.byContradiction fun g => by have := vis_rng O g; omega,
        show l + ((F.lo k a - l).toNat : Int) = F.lo k a by omega]; rfl
    · rw [part_lo (by omega), cat_nil fun j _ _ => Classical.byContradiction fun g => by have := vis_rng O g; omega]
  rw [key c (m + k) (i0 + i) a b l (by omega) (by omega),
    key (F.tr c m i0) k i (a - F.X c m i0) (b - F.h * m) (l - i0) (by omega) (by omega),
    show (i0 + i - l).toNat = (i - (l - i0)).toNat by omega]
  apply cat_congr; intro j _
  rw [← vis_tr O]; congr 1; omega
theorem orbit_tr (c m i0 k s) :
    F.orbit c (m + k) (F.time c (m + k) i0 + s) = mv (F.X c m i0) (F.h * m) (F.orbit (F.tr c m i0) k s) := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split O (F.tr c m i0) k s
  rw [orbit_at O _ k i n hn, ← mv_run, ← S_tr O, ← Int.add_assoc, ← time_tr,
    orbit_at O c (m + k) (i0 + i) n (by rw [len, ← wd_tr]; exact hn)]
omit O in
theorem mv_turn (u v s) : (mv u v s).black (mv u v s).x (mv u v s).y = s.black s.x s.y := by
  simp only [mv]; congr 1 <;> omega
theorem trn_tr (c m i0 k s) : F.trn c (m + k) (F.time c (m + k) i0 + s) = F.trn (F.tr c m i0) k s := by
  rw [trn, orbit_tr O, mv_turn]; rfl

/-! ### Summary for one family -/
omit O in
theorem S_dir (c k i) : (F.S c k i).dx = F.dx ∧ (F.S c k i).dy = F.dy := ⟨rfl, rfl⟩
/-- **Any two pieces that pass the finite check carry any two-sided sequence.** -/
theorem family (c : Int → Bool) (k : Int) :
    (∀ s, F.orbit c k (s + 1) = step (F.orbit c k s)) ∧
    (∀ i, (F.orbit c k (F.time c k i)).x = F.D * F.pos c i + F.t * k ∧ (F.orbit c k (F.time c k i)).y = F.h * k ∧
      (F.orbit c k (F.time c k i)).dx = F.dx ∧ (F.orbit c k (F.time c k i)).dy = F.dy) ∧
    (∀ (i : Int) (n : Nat), n < (F.wd c k i).length → F.trn c k (F.time c k i + n) = (F.wd c k i).getD n R) ∧
    (∀ a b, ∃ T, ∀ s, s ≤ T → (F.orbit c k s).black a b = F.wall c k a b) ∧
    (∀ a b, ∃ T, ∀ s, T ≤ s → (F.orbit c k s).black a b = F.wall c (k + 1) a b) ∧
    (∀ a b, F.h * (k - 1) + F.yh < b → F.wall c k a b = false) ∧
    (∀ a b, F.wall c (k + 1) a b = F.wall (F.sq c 1) k (a - F.t) (b - F.h)) := by
  refine ⟨orbit_step O c k, fun i => by rw [orbit_start O]; exact ⟨rfl, rfl, rfl, rfl⟩, orbit_turn O c k,
    fun a b => ⟨F.time c k (F.lo k a) - 1, fun s hs => orbit_early O c k a b s (by omega)⟩,
    fun a b => ⟨F.time c k (F.hi k a), orbit_late O c k a b⟩, wall_white O c k, fun a b => ?_⟩
  rw [Int.add_comm k 1, wall_tr O c 1 0, show F.tr c 1 0 = F.sq c 1 by funext i; simp [tr]]
  simp [X, pos_zero]

/-! ### Reading the pieces from the wall -/
/-- the square `u` columns behind the start of piece 0 in row `v`, after the laps `0 .. K - 1` -/
theorem wall_loc (d : Int → Bool) (u v : Int) (K : Nat) (hK : K ≤ F.N) (h0 : 0 ≤ u) (h1 : u < F.w (d 0))
    (h2 : F.yh - F.h < v) (h3 : v ≤ F.yh) : F.wall d K (F.D * u) v = par false (cat (F.loc d u v) 0 K) := by
  have hk : F.k0 v = 0 := by
    have := k0_spec O v
    have a := h_lt O (k := F.k0 v) (k' := 1) (by omega)
    have b := h_lt O (k := -1) (k' := F.k0 v) (by omega)
    omega
  rw [wall, hk, show ((K : Int) - 0).toNat = K by omega]
  congr 1; apply cat_congr; intro j hj
  rw [Int.zero_add]; exact lapv_loc O d u v j (by omega) h0 h1
omit O in
/-- finite check of the top row of a new wall: the first column of a piece is black exactly for a piece `false`,
and black squares of a piece do not lie too far from its start -/
def Top (F : Fam) : Prop := 1 ≤ F.N ∧ F.w true ≤ F.w false ∧
  ∀ l ∈ bits (F.p + (F.q + 1)), ∀ u < (F.w (F.win l 0)).toNat,
    (u = 0 → par false (cat (F.loc (F.win l) u F.yh) 0 1) = !F.win l 0) ∧
    (par false (cat (F.loc (F.win l) u F.yh) 0 1) = true → u + F.w false < F.w true + F.w (F.win l 0))
omit O in
theorem sq_inv (c m i) : (F.sq c m i).xor (F.ex && odd m) = c i := by simp [sq]
theorem top_aux (Q : F.Top) (c : Int → Bool) (m i u : Int) (h1 : 0 ≤ u) (h2 : u < F.w (c i)) :
    (u = 0 → F.wall c (m + 1) (F.X c m i + F.D * u) (F.h * m + F.yh) = !F.sq c m i) ∧
    (F.wall c (m + 1) (F.X c m i + F.D * u) (F.h * m + F.yh) = true → u + F.w false < F.w true + F.w (F.sq c m i)) := by
  obtain ⟨l, hl, hd⟩ := win_mem F (F.tr c m i)
  have e : F.tr c m i 0 = F.sq c m i := by simp [tr]
  have e' : F.win l 0 = F.sq c m i := by rw [hd 0 (by omega) (by omega), e]
  have h := Q.2.2 l hl u.toNat (by rw [e', w_sq O]; omega)
  have hh := O.hh
  have := wall_loc O (F.tr c m i) u F.yh 1 Q.1 (by omega) (by rw [e, w_sq O]; omega) (by omega) (by omega)
  rw [show ((1 : Nat) : Int) = 1 from rfl] at this
  rw [wall_tr O c m i, show F.X c m i + F.D * u - F.X c m i = F.D * u by omega,
    show F.h * m + F.yh - F.h * m = F.yh by omega, this]
  rw [show (u.toNat : Int) = u by omega, e'] at h
  rw [show cat (F.loc (F.win l) u F.yh) 0 1 = cat (F.loc (F.tr c m i) u F.yh) 0 1 from
    cat_congr fun j _ => loc_congr hd _ _ _] at h
  exact ⟨fun g => h.1 (by omega), h.2⟩
/-- **Reading the sequence.**  In the top row that lap `m` leaves, the square where piece `i` starts is black
exactly if piece `i` of lap `m` is `false`. -/
theorem read (Q : F.Top) (c : Int → Bool) (m i : Int) :
    F.wall c (m + 1) (F.X c m i) (F.h * m + F.yh) = !F.sq c m i := by
  have := (top_aux O Q c m i 0 (by omega) (by have := w_pos O c i; omega)).1 rfl
  simpa using this
/-- **Different sequences give different walls**, before every lap. -/
theorem injective (Q : F.Top) {c c' : Int → Bool} (k : Int)
    (h : ∀ a b, F.wall c k a b = F.wall c' k a b) : c = c' := by
  -- pieces with the same end
  have far : ∀ (c c' : Int → Bool) (i : Int), (∀ a b, F.wall c k a b = F.wall c' k a b) →
      F.pos c (i + 1) = F.pos c' (i + 1) → F.sq c (k - 1) i = false → F.sq c' (k - 1) i = false := by
    intro c c' i h hp hi
    apply Classical.byContradiction; intro hi'
    have a := read O Q c (k - 1) i
    rw [show k - 1 + 1 = k by omega, h, hi] at a
    obtain ⟨j, h1, h2⟩ := locate (w_pos O c') (F.pos c i)
    change F.pos c' j ≤ _ at h1
    change _ < F.pos c' (j + 1) at h2
    have e1 := pos_succ (F := F) c i; have e2 := pos_succ (F := F) c' i; have e3 := pos_succ (F := F) c' j
    have w1 := w_sq O c (k - 1) i; have w2 := w_sq O c' (k - 1) i; have w3 := w_sq O c' (k - 1) j
    rw [hi] at w1
    rw [show F.sq c' (k - 1) i = true by simpa using hi'] at w2
    have t := top_aux O Q c' (k - 1) j (F.pos c i - F.pos c' j) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega, show F.X c' (k - 1) j + F.D * (F.pos c i - F.pos c' j) = F.X c (k - 1) i by
      have := Int.mul_sub F.D (F.pos c i) (F.pos c' j); simp only [X]; omega, a] at t
    have t2 := t.2 rfl
    have le := Q.2.1
    rcases Int.lt_trichotomy j i with g | g | g
    · have := pos_mono O c' (show j + 1 ≤ i by omega); omega
    · subst g
      have := t.1 (by omega)
      rw [show F.sq c' (k - 1) j = true by simpa using hi'] at this; cases this
    · have := pos_mono O c' (show i + 1 ≤ j by omega); have := w_pos O c i; omega
  apply outward
  · intro i hi hj
    have hx : F.X c (k - 1) i = F.X c' (k - 1) i := by
      rw [X, X, show F.pos c i = F.pos c' i from isum_congr fun j hj' => by
        show F.w (c j) = F.w (c' j); rw [hj j (by omega) (by omega)]]
    have e1 := read O Q c (k - 1) i; have e2 := read O Q c' (k - 1) i
    rw [show k - 1 + 1 = k by omega] at e1 e2
    rw [hx, h, e2] at e1
    simpa [sq] using e1.symm
  · intro i hi hj
    have hp : F.pos c (i + 1) = F.pos c' (i + 1) :=
      isum_congr fun j hj' => by show F.w (c j) = F.w (c' j); rw [hj j (by omega) (by omega)]
    have a := far c c' i h hp
    have b := far c' c i (fun a b => (h a b).symm) hp.symm
    rw [← sq_inv (F := F) c (k - 1) i, ← sq_inv (F := F) c' (k - 1) i]
    cases h1 : F.sq c (k - 1) i
    · rw [a h1]
    · cases h2 : F.sq c' (k - 1) i
      · rw [b h2] at h1; cases h1
      · rfl

/-! ### Periodic sequences -/
omit O in
theorem tr0 (c i0) : F.tr c 0 i0 = fun i => c (i0 + i) := by
  funext i; simp [tr, sq, show odd 0 = false from rfl]
/-- moving the wall by the length of the pieces `0 .. n - 1` gives the wall of the shifted sequence -/
theorem wall_move (c k n a b) : F.wall c k (a + F.D * F.pos c n) b = F.wall (fun i => c (n + i)) k a b := by
  have h := wall_tr O c 0 n k (a + F.D * F.pos c n) b
  rw [Int.zero_add, tr0] at h
  rw [h]; congr 1 <;> simp [X]
/-- the wall comes back after `n` pieces exactly if the sequence does -/
theorem move_iff (Q : F.Top) (c k n) :
    (∀ a b, F.wall c k (a + F.D * F.pos c n) b = F.wall c k a b) ↔ ∀ i, c (n + i) = c i := by
  constructor
  · intro h i
    exact congrFun (injective O Q (c := fun i => c (n + i)) k fun a b => by rw [← wall_move O, h]) i
  · intro h a b; rw [wall_move O, show (fun i => c (n + i)) = c from funext h]
omit O in
/-- the turn word of pieces `0 .. n - 1` on lap `k` -/
def wordOf (F : Fam) (c : Int → Bool) (k : Int) (n : Nat) : List Bool := cat (F.wd c k) 0 n
omit O in
theorem time_word (c k) : ∀ n : Nat, F.time c k n = (F.wordOf c k n).length
  | 0 => rfl
  | n + 1 => by
    have := time_succ (F := F) c k n; have := time_word c k n
    simp only [wordOf, cat, List.length_append, Int.zero_add, len] at *
    rw [show ((n + 1 : Nat) : Int) = n + 1 by omega]; omega
theorem word_turn (c k) : ∀ (n s : Nat), s < (F.wordOf c k n).length → F.trn c k s = (F.wordOf c k n).getD s R
  | 0, s, h => by simp [wordOf, cat] at h
  | n + 1, s, h => by
    have ht := time_word (F := F) c k n
    have e : F.wordOf c k (n + 1) = F.wordOf c k n ++ F.wd c k n := by simp [wordOf, cat]
    rw [e] at h ⊢
    by_cases g : s < (F.wordOf c k n).length
    · rw [word_turn c k n s g, getD_left _ _ _ g]
    · rw [getD_right _ _ _ (by omega), ← orbit_turn O c k n _ (by simp at h; omega), ht]
      congr 1; omega
theorem orbit_move (c k s) (n : Int) (h : ∀ i, c (n + i) = c i) :
    F.orbit c k (F.time c k n + s) = mv (F.D * F.pos c n) 0 (F.orbit c k s) := by
  have := orbit_tr O c 0 n k s
  rw [Int.zero_add, tr0, show (fun i => c (n + i)) = c from funext h] at this
  rw [this]; simp [X]
/-- **A periodic sequence gives a periodic turn word**, at all times, positive and negative. -/
theorem periodic_turns (c k) (n : Nat) (hn : 0 < n) (h : ∀ i, c (n + i) = c i) (s : Int) :
    F.trn c k s = (F.wordOf c k n).getD (s % (F.wordOf c k n).length).toNat R := by
  have hT := time_word (F := F) c k n
  have h0 := time_mono O c k (show (0 : Int) ≤ n by omega)
  rw [show F.time c k 0 = 0 from rfl] at h0
  generalize hL : ((F.wordOf c k n).length : Int) = T at *
  have st : ∀ s, F.trn c k (T + s) = F.trn c k s := fun s => by
    rw [trn, ← hT, orbit_move O c k s n h, mv_turn]; rfl
  have a : ∀ (m : Nat) s, F.trn c k (T * m + s) = F.trn c k s := by
    intro m; induction m with
    | zero => intro s; simp
    | succ m ih =>
      intro s
      rw [show T * ((m + 1 : Nat) : Int) + s = T + (T * m + s) by
        rw [show ((m + 1 : Nat) : Int) = m + 1 by omega, Int.mul_add]; omega, st, ih]
  have r1 := Int.emod_nonneg s (show T ≠ 0 by omega)
  have r2 := Int.emod_lt_of_pos s (show 0 < T by omega)
  have r3 := Int.mul_ediv_add_emod s T
  have fin : F.trn c k s = F.trn c k (s % T) := by
    by_cases g : 0 ≤ s / T
    · have := a (s / T).toNat (s % T)
      rwa [show ((s / T).toNat : Int) = s / T by omega, r3] at this
    · have := a (-(s / T)).toNat s
      rw [show ((-(s / T)).toNat : Int) = -(s / T) by omega, Int.mul_neg,
        show -(T * (s / T)) + s = s % T by omega] at this
      exact this.symm
  rw [fin, ← word_turn O c k n _ (by omega)]; congr 1; omega
/-! ### Finite pieces: a pass over pieces `i .. i + n - 1` on any board that agrees locally -/
/-- the box that a pass over the pieces `i .. i + n - 1` of lap `k` can reach -/
def Box (F : Fam) (c : Int → Bool) (k i j a b : Int) : Prop :=
  (F.pos c i + F.ul ≤ F.D * (a - F.t * k) ∧ F.D * (a - F.t * k) ≤ F.pos c j + F.uh) ∧
    F.h * k + F.yl ≤ b ∧ b ≤ F.h * k + F.yh
/-- **Finite version.**  Let the ant stand at the start of piece `i` on any board which agrees in the box with
the board of the infinite wall.  Then after the time of `n` pieces it stands at the start of piece `i + n`; in
the box the board again agrees with the one of the infinite wall, and outside the box nothing has changed. -/
theorem finite_pass (c : Int → Bool) (k i : Int) (s : State) : ∀ n : Nat,
    (s.x = F.X c k i ∧ s.y = F.h * k ∧ s.dx = F.dx ∧ s.dy = F.dy) →
    (∀ a b, F.Box c k i (i + n) a b → s.black a b = (F.S c k i).black a b) →
    let z := run (F.time c k (i + n) - F.time c k i).toNat s
    (z.x = F.X c k (i + n) ∧ z.y = F.h * k ∧ z.dx = F.dx ∧ z.dy = F.dy) ∧
    (∀ a b, s.black a b = (F.S c k i).black a b → z.black a b = (F.S c k (i + n)).black a b) ∧
    (∀ a b, ¬ F.Box c k i (i + n) a b → z.black a b = s.black a b)
  | 0, hp, hb => by
    rw [show i + ((0 : Nat) : Int) = i by omega, show (F.time c k i - F.time c k i).toNat = 0 by omega]
    exact ⟨hp, fun _ _ h => h, fun _ _ _ => rfl⟩
  | n + 1, hp, hb => by
    have m1 := pos_mono O c (show i ≤ i + n by omega)
    have m2 := pos_mono O c (show i + n ≤ i + n + 1 by omega)
    have t1 := time_succ (F := F) c k (i + n); have t2 := time_mono O c k (show i ≤ i + n by omega)
    have box0 : ∀ a b, F.Box c k i (i + n) a b → F.Box c k i (i + n + 1) a b := by
      intro a b h; unfold Box at *; omega
    rw [show i + ((n + 1 : Nat) : Int) = i + n + 1 by omega] at hb ⊢
    have ih := finite_pass c k i s n hp (fun a b h => hb a b (box0 a b h))
    dsimp only at ih ⊢
    rw [show (F.time c k (i + n + 1) - F.time c k i).toNat = (F.time c k (i + n) - F.time c k i).toNat
      + (F.wd c k (i + n)).length by simp only [len] at t1; omega, run_add]
    generalize run (F.time c k (i + n) - F.time c k i).toNat s = z at ih ⊢
    obtain ⟨p1, p2, p3⟩ := ih
    have box : ∀ a b, F.vis c k (i + n) a b ≠ [] → F.Box c k i (i + n + 1) a b := by
      intro a b h; have := vis_bnd O h; unfold Box; omega
    have ag := agree (F.wd c k (i + n)) z (F.S c k (i + n)) (S_foll O c k (i + n)) p1 (fun a b h => by
      rw [S_vis] at h; exact p2 a b (hb a b (box a b h)))
    rw [S_run O] at ag
    refine ⟨ag.1, fun a b h => (ag.2 a b).1 (p2 a b h), fun a b h => ?_⟩
    rw [(ag.2 a b).2 (by rw [S_vis]; exact Classical.byContradiction fun g => h (box a b g)),
      p3 a b fun g => h (box0 a b g)]
end Fam

/-! ## Walls with one turn word -/
/-- `W` is the turn word of a wall that every lap rebuilds: there are boards `Wl k` and complete two-sided
trajectories `o k` of the ant such that lap `k` finds `Wl k`, leaves `Wl (k + 1)` and makes the turns
`... W W W ...`; one period moves the ant by `(u, 0)`, one lap moves everything by `(t, h)`, and all rows
above row `h k + y0` are white before lap `k`. -/
def IsWall (W : List Bool) (u t h : Int) : Prop :=
  ∃ (Wl : Int → Int → Int → Bool) (o : Int → Int → State) (y0 : Int), ∀ k,
    (∀ s, o k (s + 1) = step (o k s)) ∧
    (∀ s, (o k s).black (o k s).x (o k s).y = W.getD (s % W.length).toNat R) ∧
    (∀ a b, ∃ T, ∀ s, s ≤ T → (o k s).black a b = Wl k a b) ∧
    (∀ a b, ∃ T, ∀ s, T ≤ s → (o k s).black a b = Wl (k + 1) a b) ∧
    (∀ a b, h * k + y0 < b → Wl k a b = false) ∧
    (∀ s, o k (s + W.length) = mv u 0 (o k s)) ∧
    (∀ a b, Wl k (a + u) b = Wl k a b) ∧
    (∀ s, o (k + 1) s = mv t h (o k s)) ∧
    (∀ a b, Wl (k + 1) a b = Wl k (a - t) (b - h))

/-- a sequence of period `n` which looks the same one lap later from piece `i0` -/
theorem Fam.Ok.isWall {F : Fam} (O : F.Ok) (c : Int → Bool) (n : Nat) (i0 : Int) (hn : 0 < n)
    (hp : ∀ i, c (n + i) = c i) (hs : ∀ i, F.sq c 1 (i0 + i) = c i) (W : List Bool) (u t : Int)
    (hW : F.wordOf c 0 n = W) (hu : F.D * F.pos c n = u) (ht : F.D * F.pos c i0 + F.t = t) : IsWall W u t F.h := by
  have hc : F.tr c 1 i0 = c := funext hs
  have hX : F.X c 1 i0 = t := by rw [Fam.X, Int.mul_one, ht]
  have next : ∀ k s, F.orbit c (k + 1) (F.time c (k + 1) (i0 * (k + 1)) + s)
      = mv t F.h (F.orbit c k (F.time c k (i0 * k) + s)) := by
    intro k s
    have h := Fam.orbit_tr O c 1 i0 k (F.time c k (i0 * k) + s)
    have h2 := Fam.time_tr (F := F) c 1 i0 k (i0 * k)
    rw [hc] at h h2
    rw [← Int.add_assoc, ← h2, hX, Int.mul_one, Int.add_comm 1 k,
      show i0 + i0 * k = i0 * (k + 1) by rw [Int.mul_add]; omega] at h
    exact h
  have turn : ∀ k s, F.trn c k (F.time c k (i0 * k) + s) = F.trn c 0 s := by
    have st : ∀ k s, F.trn c (k + 1) (F.time c (k + 1) (i0 * (k + 1)) + s)
        = F.trn c k (F.time c k (i0 * k) + s) := fun k s => by rw [Fam.trn, next, Fam.mv_turn]; rfl
    have z : ∀ s, F.trn c 0 (F.time c 0 (i0 * 0) + s) = F.trn c 0 s := fun s => by
      rw [Int.mul_zero, show F.time c 0 0 = 0 from rfl, Int.zero_add]
    have a : ∀ (m : Nat) s, F.trn c m (F.time c m (i0 * m) + s) = F.trn c 0 s := by
      intro m; induction m with
      | zero => exact z
      | succ m ih => intro s; exact (st m s).trans (ih s)
    have b : ∀ (m : Nat) s, F.trn c (-(m : Int)) (F.time c (-(m : Int)) (i0 * -(m : Int)) + s) = F.trn c 0 s := by
      intro m; induction m with
      | zero => exact z
      | succ m ih =>
        intro s; have := st (-((m + 1 : Nat) : Int)) s
        rw [show -((m + 1 : Nat) : Int) + 1 = -(m : Int) by omega] at this
        rw [← this, ih]
    intro k s
    by_cases hk : 0 ≤ k
    · have := a k.toNat s; rwa [show (k.toNat : Int) = k by omega] at this
    · have := b (-k).toNat s; rwa [show -((-k).toNat : Int) = k by omega] at this
  have len : ∀ k, F.time c k (i0 * k + n) = F.time c k (i0 * k) + W.length := by
    have st : ∀ k, F.time c (k + 1) (i0 * (k + 1) + n) - F.time c (k + 1) (i0 * (k + 1))
        = F.time c k (i0 * k + n) - F.time c k (i0 * k) := by
      intro k
      have h1 := Fam.time_tr (F := F) c 1 i0 k (i0 * k)
      have h2 := Fam.time_tr (F := F) c 1 i0 k (i0 * k + n)
      rw [hc, Int.add_comm 1 k] at h1 h2
      rw [show i0 * (k + 1) = i0 + i0 * k by rw [Int.mul_add]; omega,
        show i0 + i0 * k + (n : Int) = i0 + (i0 * k + n) by omega]; omega
    have z : F.time c 0 (i0 * 0 + n) - F.time c 0 (i0 * 0) = W.length := by
      rw [Int.mul_zero, Int.zero_add, show F.time c 0 0 = 0 from rfl, Fam.time_word, hW]; omega
    have a : ∀ m : Nat, F.time c m (i0 * m + n) - F.time c m (i0 * m) = W.length := by
      intro m; induction m with
      | zero => exact z
      | succ m ih => exact (st m).trans ih
    have b : ∀ m : Nat, F.time c (-(m : Int)) (i0 * -(m : Int) + n) - F.time c (-(m : Int)) (i0 * -(m : Int)) = W.length := by
      intro m; induction m with
      | zero => exact z
      | succ m ih =>
        have := st (-((m + 1 : Nat) : Int))
        rw [show -((m + 1 : Nat) : Int) + 1 = -(m : Int) by omega] at this
        rw [← this, ih]
    intro k
    by_cases hk : 0 ≤ k
    · have := a k.toNat; rw [show (k.toNat : Int) = k by omega] at this; omega
    · have := b (-k).toNat; rw [show -((-k).toNat : Int) = k by omega] at this; omega
  refine ⟨F.wall c, fun k s => F.orbit c k (F.time c k (i0 * k) + s), F.yh, fun k =>
    ⟨fun s => ?_, fun s => ?_, fun a b => ?_, fun a b => ?_, fun a b h => ?_, fun s => ?_, fun a b => ?_, next k,
      fun a b => ?_⟩⟩
  · dsimp only; rw [← Int.add_assoc]; exact Fam.orbit_step O c k _
  · rw [← hW, ← Fam.periodic_turns O c 0 n hn hp s]; exact turn k s
  · exact ⟨F.time c k (F.lo k a) - 1 - F.time c k (i0 * k), fun s hs => Fam.orbit_early O c k a b _ (by omega)⟩
  · exact ⟨F.time c k (F.hi k a) - F.time c k (i0 * k), fun s hs => Fam.orbit_late O c k a b _ (by omega)⟩
  · have := O.hh; exact Fam.wall_white O c k a b (by rw [Int.mul_sub]; omega)
  · -- one period along the wall
    have h := Fam.orbit_tr O c 0 n k (F.time c k (i0 * k) + s)
    have h2 := Fam.time_tr (F := F) c 0 n k (i0 * k)
    rw [Fam.tr0, show (fun i => c (n + i)) = c from funext hp, Int.zero_add] at h h2
    have h3 := len k
    rw [Int.add_comm (i0 * k) (n : Int)] at h3
    dsimp only
    rw [show F.time c k (i0 * k) + (s + W.length) = F.time c k n + (F.time c k (i0 * k) + s) by omega, h]
    simp [Fam.X, hu]
  · rw [← hu, Fam.wall_move O, show (fun i => c (n + i)) = c from funext hp]
  · rw [Int.add_comm k 1, Fam.wall_tr O c 1 i0, hc, hX, Int.mul_one]

def A : List Bool := [R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,L,L,L,R,L]
def B : List Bool := [L,R,R,L]
def X6 : List Bool := [R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,L,R,R,R,R,L,L,R,L,R,R,R,R,L,L,L,L,R,L,L,R,L,R,R,L]
def west : Fam :=
  { P := fun t => if t then B else A, ex := true, w := fun _ => 2, m := 2, D := -1, t := 1, h := 1, dx := -1, dy := 0,
    ul := -1, uh := 1, yl := -2, yh := 1, N := 4, p := 0, q := 2 }
def east : Fam :=
  { P := fun t => if t then B else X6, ex := false, w := fun t => if t then 2 else 6, m := 2, D := 1, t := -1, h := 1,
    dx := 1, dy := 0, ul := -1, uh := 5, yl := -1, yh := 3, N := 5, p := 2, q := 3 }
/-- one piece only (both letters stand for the same word) -/
def single (W : List Bool) (m D t h dx dy ul uh yl yh : Int) (N p q : Nat) : Fam :=
  { P := fun _ => W, ex := false, w := fun _ => m, m, D, t, h, dx, dy, ul, uh, yl, yh, N, p, q }
theorem west_ok : west.Ok := by
  constructor <;> decide +kernel
theorem east_ok : east.Ok := by
  constructor <;> decide +kernel
theorem west_top : west.Top := by unfold Fam.Top; decide +kernel
theorem east_top : east.Top := by unfold Fam.Top; decide +kernel

/-! ## The two families -/
theorem isum_const (w : Int) (i : Int) : isum (fun _ => w) i = w * i := by
  have a : ∀ n : Nat, isum (fun _ => w) n = w * n := by
    intro n; induction n with
    | zero => simp [isum_zero]
    | succ n ih =>
      have := isum_succ (fun _ => w) n
      rw [show ((n + 1 : Nat) : Int) = n + 1 by omega, Int.mul_add]; omega
  have b : ∀ n : Nat, isum (fun _ => w) (-(n : Int)) = w * -(n : Int) := by
    intro n; induction n with
    | zero => simp [isum_zero]
    | succ n ih =>
      have := isum_succ (fun _ => w) (-((n + 1 : Nat) : Int))
      rw [show -((n + 1 : Nat) : Int) + 1 = -(n : Int) by omega] at this
      have e : w * -(n : Int) = w * -((n + 1 : Nat) : Int) + w := by
        rw [show -(n : Int) = -((n + 1 : Nat) : Int) + 1 by omega, Int.mul_add]; omega
      omega
  by_cases h : 0 ≤ i
  · have := a i.toNat; rwa [show (i.toNat : Int) = i by omega] at this
  · have := b (-i).toNat; rwa [show -((-i).toNat : Int) = i by omega] at this
theorem west_pos (c i) : west.pos c i = 2 * i := isum_const 2 i

/-- the piece `i` that the ant runs on lap `k` in the west family: `c i = false` means `A` on even and `B` on odd laps -/
def westWord (c : Int → Bool) (k i : Int) : List Bool := if (c i).xor (odd k) then B else A
def eastWord (c : Int → Bool) (i : Int) : List Bool := if c i then B else X6
/-- number of squares of wall from the start of piece 0 to the start of piece `i` in the east family -/
def eastPos (c : Int → Bool) (i : Int) : Int := isum (fun i => if c i then 2 else 6) i

/-- **West: every two-sided sequence of `A` and `B`.**  For every `c : Int → Bool` and every lap `k`:
1. `west.orbit c k` is a complete two-sided trajectory of Langton's ant;
2. at time `west.time c k i` the ant stands at `(-2 i + k, k)`, heading in direction `(-1, 0)`;
3. from there it makes exactly the turns of piece `i`: `A` or `B` as `c i` says, exchanged on odd laps;
4. every square has at all early times the colour given by `west.wall c k`,
5. and at all late times the colour given by `west.wall c (k + 1)`, the board that the next lap finds;
6. rows above row `k` are white before lap `k`;
7. the next wall is the wall of the exchanged sequence, one row out and one column against the ant;
8. two laps later the board and the whole trajectory are the same, moved by `(2, 2)`;
9. the top row that lap `k` leaves is black at the start of piece `i` exactly if this was a piece `A`. -/
theorem west_walls (c : Int → Bool) (k : Int) :
    (∀ s, west.orbit c k (s + 1) = step (west.orbit c k s)) ∧
    (∀ i, (west.orbit c k (west.time c k i)).x = -2 * i + k ∧ (west.orbit c k (west.time c k i)).y = k ∧
      (west.orbit c k (west.time c k i)).dx = -1 ∧ (west.orbit c k (west.time c k i)).dy = 0) ∧
    (∀ (i : Int) (n : Nat), n < (westWord c k i).length → (west.orbit c k (west.time c k i + n)).black
      (west.orbit c k (west.time c k i + n)).x (west.orbit c k (west.time c k i + n)).y = (westWord c k i).getD n R) ∧
    (∀ a b, ∃ T, ∀ s, s ≤ T → (west.orbit c k s).black a b = west.wall c k a b) ∧
    (∀ a b, ∃ T, ∀ s, T ≤ s → (west.orbit c k s).black a b = west.wall c (k + 1) a b) ∧
    (∀ a b, k < b → west.wall c k a b = false) ∧
    (∀ a b, west.wall c (k + 1) a b = west.wall (fun i => !c i) k (a - 1) (b - 1)) ∧
    ((∀ a b, west.wall c (k + 2) a b = west.wall c k (a - 2) (b - 2)) ∧
      ∀ s, west.orbit c (k + 2) s = mv 2 2 (west.orbit c k s)) ∧
    (∀ i, west.wall c (k + 1) (-2 * i + k) (k + 1) = !((c i).xor (odd k))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Fam.family west_ok c k
  have e0 : west.tr c 2 0 = c := by funext i; simp [Fam.tr, Fam.sq, show odd 2 = false from rfl]
  have x0 : west.X c 2 0 = 2 := rfl
  refine ⟨h1, fun i => ?_, h3, h4, h5, fun a b h => h6 a b ?_, fun a b => ?_, ⟨fun a b => ?_, fun s => ?_⟩, fun i => ?_⟩
  · have := h2 i; rw [west_pos] at this
    simp only [west] at this ⊢; omega
  · simp only [west]; omega
  · rw [h7, show west.sq c 1 = fun i => !c i by funext i; simp [Fam.sq, west, show odd 1 = true from rfl]]; rfl
  · rw [Int.add_comm k 2, Fam.wall_tr west_ok c 2 0, e0, x0]; rfl
  · have := Fam.orbit_tr west_ok c 2 0 k s
    rwa [e0, x0, show west.time c (2 + k) 0 = 0 from rfl, Int.zero_add, Int.add_comm 2 k] at this
  · have := Fam.read west_ok west_top c k i
    simp only [Fam.X, west_pos, Fam.sq] at this
    simp only [west, Bool.true_and] at this ⊢
    rw [← this]; congr 1 <;> omega
theorem west_injective {c c' : Int → Bool} (k : Int) (h : ∀ a b, west.wall c k a b = west.wall c' k a b) : c = c' :=
  Fam.injective west_ok west_top k h

/-- **East: every two-sided sequence of `X` and `B`.**  As `west_walls`, with the ant heading in direction
`(1, 0)`; every lap reproduces the same sequence, one row out and one column against the ant. -/
theorem east_walls (c : Int → Bool) (k : Int) :
    (∀ s, east.orbit c k (s + 1) = step (east.orbit c k s)) ∧
    (∀ i, (east.orbit c k (east.time c k i)).x = eastPos c i - k ∧ (east.orbit c k (east.time c k i)).y = k ∧
      (east.orbit c k (east.time c k i)).dx = 1 ∧ (east.orbit c k (east.time c k i)).dy = 0) ∧
    (∀ (i : Int) (n : Nat), n < (eastWord c i).length → (east.orbit c k (east.time c k i + n)).black
      (east.orbit c k (east.time c k i + n)).x (east.orbit c k (east.time c k i + n)).y = (eastWord c i).getD n R) ∧
    (∀ a b, ∃ T, ∀ s, s ≤ T → (east.orbit c k s).black a b = east.wall c k a b) ∧
    (∀ a b, ∃ T, ∀ s, T ≤ s → (east.orbit c k s).black a b = east.wall c (k + 1) a b) ∧
    (∀ a b, k + 2 < b → east.wall c k a b = false) ∧
    ((∀ a b, east.wall c (k + 1) a b = east.wall c k (a + 1) (b - 1)) ∧
      ∀ s, east.orbit c (k + 1) s = mv (-1) 1 (east.orbit c k s)) ∧
    (∀ i, east.wall c (k + 1) (eastPos c i - k) (k + 3) = !c i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Fam.family east_ok c k
  have sq : ∀ k, east.sq c k = c := by intro k; funext i; simp [Fam.sq, east]
  have e0 : east.tr c 1 0 = c := by funext i; simp [Fam.tr, sq]
  have x0 : east.X c 1 0 = -1 := rfl
  have hw : ∀ i, east.wd c k i = eastWord c i := by intro i; rw [Fam.wd, sq]; rfl
  refine ⟨h1, fun i => ?_, fun i n h => ?_, h4, h5, fun a b h => h6 a b ?_, ⟨fun a b => ?_, fun s => ?_⟩, fun i => ?_⟩
  · have := h2 i
    simp only [show east.pos c i = eastPos c i from rfl] at this
    simp only [east] at this ⊢; omega
  · rw [← hw] at h ⊢; exact h3 i n h
  · simp only [east]; omega
  · rw [h7, sq]; show east.wall c k (a - -1) (b - 1) = _; congr 1
  · have := Fam.orbit_tr east_ok c 1 0 k s
    rwa [e0, x0, show east.time c (1 + k) 0 = 0 from rfl, Int.zero_add, Int.add_comm 1 k] at this
  · have := Fam.read east_ok east_top c k i
    simp only [Fam.X, show east.pos c i = eastPos c i from rfl, sq] at this
    simp only [east] at this ⊢
    rw [← this]; congr 1 <;> omega
theorem east_injective {c c' : Int → Bool} (k : Int) (h : ∀ a b, east.wall c k a b = east.wall c' k a b) : c = c' :=
  Fam.injective east_ok east_top k h

/-- **The east family as a memory that every lap copies**, without reference to the definitions above: an injective
map from two-sided sequences to boards, each reproduced by every lap, moved by `(-1, 1)`. -/
theorem copying_memory : ∃ (W : (Int → Bool) → Int → Int → Int → Bool) (o : (Int → Bool) → Int → Int → State),
    (∀ c c' k, W c k = W c' k → c = c') ∧
    ∀ c k, (∀ s, o c k (s + 1) = step (o c k s)) ∧
      (∀ a b, ∃ T, ∀ s, s ≤ T → (o c k s).black a b = W c k a b) ∧
      (∀ a b, ∃ T, ∀ s, T ≤ s → (o c k s).black a b = W c (k + 1) a b) ∧
      (∀ a b, k + 2 < b → W c k a b = false) ∧
      (∀ a b, W c (k + 1) a b = W c k (a + 1) (b - 1)) := by
  refine ⟨east.wall, east.orbit, fun c c' k h => east_injective k fun a b => congrFun (congrFun h a) b, fun c k => ?_⟩
  obtain ⟨h1, _, _, h4, h5, h6, h7, _⟩ := east_walls c k
  exact ⟨h1, h4, h5, h6, h7.1⟩

/-! ## Every period, and infinitely many different walls -/
/-- `B` at the multiples of `n`, the other piece elsewhere -/
def mark (n : Nat) (i : Int) : Bool := decide (i % n = 0)
theorem mark_period (n : Nat) (j : Int) : (∀ i, mark n (j + i) = mark n i) ↔ (n : Int) ∣ j := by
  constructor
  · intro h
    have := h 0
    simp only [mark, Int.add_zero, Int.zero_emod, decide_true, decide_eq_true_eq] at this
    exact Int.dvd_of_emod_eq_zero this
  · rintro ⟨m, rfl⟩ i
    simp only [mark, Int.mul_add_emod_self_left]
/-- **Every number of pieces is a least period.**  The wall of `mark n` comes back after `j` pieces exactly if
`n` divides `j`, and on every lap the turns are the `n`-piece word `wordOf` repeated for ever. -/
theorem every_period (F : Fam) (hF : F = west ∨ F = east) (n : Nat) (hn : 0 < n) (k : Int) :
    (∀ j, (∀ a b, F.wall (mark n) k (a + F.D * F.pos (mark n) j) b = F.wall (mark n) k a b) ↔ (n : Int) ∣ j) ∧
    ∀ s, F.trn (mark n) k s =
      (F.wordOf (mark n) k n).getD (s % (F.wordOf (mark n) k n).length).toNat R := by
  have O : F.Ok := by rcases hF with rfl | rfl; exact west_ok; exact east_ok
  have Q : F.Top := by rcases hF with rfl | rfl; exact west_top; exact east_top
  exact ⟨fun j => (Fam.move_iff O Q _ k j).trans (mark_period n j),
    Fam.periodic_turns O _ k n hn ((mark_period n n).2 (Int.dvd_refl _))⟩
/-- **Infinitely many walls**: no two of the walls `mark 1`, `mark 2`, ... are translates of each other, on any laps. -/
theorem no_translate (n m : Nat) (k k' u v : Int)
    (h : ∀ a b, west.wall (mark n) k a b = west.wall (mark m) k' (a - u) (b - v)) : n = m := by
  have e : ∀ j : Int, (n : Int) ∣ j ↔ (m : Int) ∣ j := by
    intro j
    rw [← mark_period n j, ← mark_period m j, ← Fam.move_iff west_ok west_top _ k j,
      ← Fam.move_iff west_ok west_top _ k' j, west_pos, west_pos]
    constructor
    · intro g a b
      have := g (a + u) (b + v)
      rw [h, h] at this
      rw [show a + u + west.D * (2 * j) - u = a + west.D * (2 * j) by omega, show b + v - v = b by omega,
        show a + u - u = a by omega] at this
      exact this
    · intro g a b
      rw [h, h, show a + west.D * (2 * j) - u = a - u + west.D * (2 * j) by omega, g]
  have a := (e m).2 (Int.dvd_refl _); have b := (e n).1 (Int.dvd_refl _)
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 a) (Int.natCast_dvd_natCast.1 b)

/-! ## The twelve known walls -/
def fL20a : Fam := 
  single [R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,L,L,L,R,L] 2 (-1) (1) 3 (-1) (0) (-1) 1 (-2) 1 2 0 1
theorem fL20a_ok : fL20a.Ok := by
  constructor <;> decide +kernel
def fL20b : Fam := 
  single [R,R,R,R,L,R,R,R,R,L,R,L,L,L,L,R,L,L,L,L] 2 (-1) (1) 1 (0) (1) (-1) 3 (-2) 1 4 1 2
theorem fL20b_ok : fL20b.Ok := by
  constructor <;> decide +kernel
def fW48 : Fam := 
  single [R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,R,R,R,R,L,R,R,L,R,R,L,R,R,L,L,R,R,R,R,L,L,R,R,L,L,L,L,R,R,L,L,R,L] 4 (-1) (2) 4 (-1) (0) (-1) 3 (-4) 1 2 0 1
theorem fW48_ok : fW48.Ok := by
  constructor <;> decide +kernel
def fW16 : Fam := 
  single [R,R,R,R,L,R,L,R,L,L,L,L,R,L,R,L] 4 (-1) (-1) 1 (-1) (0) (-1) 3 (-3) 1 5 1 1
theorem fW16_ok : fW16.Ok := by
  constructor <;> decide +kernel
def fV32 : Fam := 
  single [R,R,R,R,L,R,L,L,L,L,R,R,R,R,L,R,L,L,L,L,R,L,R,R,R,R,L,L,L,L,R,L] 4 (-1) (2) 2 (-1) (0) (-1) 3 (-3) 1 3 0 2
theorem fV32_ok : fV32.Ok := by
  constructor <;> decide +kernel
def fE48 : Fam := 
  single [R,R,R,R,L,L,R,L,R,R,R,R,L,L,L,L,R,L,R,R,L,L,L,L,R,R,L,R,R,R,R,L,L,L,L,R,L,R,R,R,R,L,L,L,L,R,L,L] 4 (1) (-1) 1 (-1) (0) (0) 5 (-5) 1 7 1 2
theorem fE48_ok : fE48.Ok := by
  constructor <;> decide +kernel
/-- a word written with the letters `R` and `L` -/
def turns (s : String) : List Bool := s.toList.map (· == 'L')
theorem pieces : A = turns "RRRRLRRRRLLLLRLLLLRL" ∧ B = turns "LRRL" ∧
    X6 = turns "RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRL" := by decide +kernel
/-- the turn word of the whole wall, one-piece families -/
theorem single_isWall {F : Fam} (O : F.Ok) (hex : F.ex = false) (W : List Bool) (u : Int)
    (hW : F.wordOf (fun _ => false) 0 1 = W) (hu : F.D * F.pos (fun _ => false) 1 = u) : IsWall W u F.t F.h :=
  O.isWall (fun _ => false) 1 0 (by omega) (fun _ => rfl) (fun i => by simp [Fam.sq, hex]) W u F.t hW hu
    (by rw [Fam.pos_zero]; simp)
theorem east_isWall (c : Int → Bool) (n : Nat) (hn : 0 < n) (hp : ∀ i, c (n + i) = c i) (W : List Bool) (u : Int)
    (hW : east.wordOf c 0 n = W) (hu : east.D * east.pos c n = u) : IsWall W u (-1) 1 :=
  east_ok.isWall c n 0 hn hp (fun i => by simp [Fam.sq, east]) W u (-1) hW hu (by rfl)

/- Inside the families.  The words are those of `research/spiral-walls/forward/README.md`, up to the starting point. -/
theorem wall_W24 : IsWall (turns "RRRRLRRRRLLLLRLLLLRLLRRL") (-4) (-1) 1 :=
  west_ok.isWall (fun i => decide (i % 2 = 1)) 2 1 (by omega) (fun i => decide_eq_decide.2 (by omega))
    (fun i => by simp only [Fam.sq, west]; rcases Int.emod_two_eq i with h | h <;> simp [odd, h, Int.add_emod])
    _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem wall_W48b : IsWall (turns "RRRRLRRRRLLLLRLLLLRLRRRRLRRRRLLLLRLLLLRLLRRLLRRL") (-8) (-3) 1 :=
  west_ok.isWall (fun i => decide (2 ≤ i % 4)) 4 2 (by omega) (fun i => decide_eq_decide.2 (by omega))
    (fun i => by
      have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      simp only [Fam.sq, west]
      rcases this with h | h | h | h <;> simp [show odd 1 = true from rfl, h, Int.add_emod])
    _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem wall_E4 : IsWall (turns "LRRL") 2 (-1) 1 :=
  east_isWall (fun _ => true) 1 (by omega) (fun _ => rfl) _ _ (by decide +kernel) (by decide +kernel)
theorem wall_E40 : IsWall (turns "RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRL") 6 (-1) 1 :=
  east_isWall (fun _ => false) 1 (by omega) (fun _ => rfl) _ _ (by decide +kernel) (by decide +kernel)
theorem wall_E44 : IsWall (turns "RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRLLRRL") 8 (-1) 1 :=
  east_isWall (fun i => decide (i % 2 = 1)) 2 (by omega) (fun i => decide_eq_decide.2 (by omega)) _ _ (by decide +kernel) (by decide +kernel)
theorem wall_E48b : IsWall (turns "RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRLLRRLLRRL") 10 (-1) 1 :=
  east_isWall (fun i => decide (1 ≤ i % 3)) 3 (by omega) (fun i => decide_eq_decide.2 (by omega)) _ _ (by decide +kernel) (by decide +kernel)

/- Outside the families: one turn word each. -/
theorem wall_L20a : IsWall (turns "RRRRLRRRRLLLLRLLLLRL") (-2) 1 3 :=
  single_isWall fL20a_ok rfl _ _ (by decide +kernel) (by decide +kernel)
theorem wall_L20b : IsWall (turns "RRRRLRRRRLRLLLLRLLLL") (-2) 1 1 :=
  single_isWall fL20b_ok rfl _ _ (by decide +kernel) (by decide +kernel)
theorem wall_W16 : IsWall (turns "RRRRLRLRLLLLRLRL") (-4) (-1) 1 :=
  single_isWall fW16_ok rfl _ _ (by decide +kernel) (by decide +kernel)
theorem wall_V : IsWall (turns "RRRRLRLLLLRRRRLRLLLLRLRRRRLLLLRL") (-4) 2 2 :=
  single_isWall fV32_ok rfl _ _ (by decide +kernel) (by decide +kernel)
theorem wall_W48 : IsWall (turns "RRRRLRRRRLLLLRLRRRRLRRLRRLRRLLRRRRLLRRLLLLRRLLRL") (-4) 2 4 :=
  single_isWall fW48_ok rfl _ _ (by decide +kernel) (by decide +kernel)
theorem wall_E48 : IsWall (turns "RRRRLLRLRRRRLLLLRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLL") 4 (-1) 1 :=
  single_isWall fE48_ok rfl _ _ (by decide +kernel) (by decide +kernel)

/- The two alternating pairs: 28 and 44 steps for 6 squares, 32 and 64 steps for 8 squares.
By `Fam.periodic_turns` a sequence of period `n` has the turn word `wordOf c k n` on every lap `k`. -/
theorem pair_28_44 : let c := fun i : Int => decide (1 ≤ i % 3)
    (∀ i, c (3 + i) = c i) ∧ west.wordOf c 0 3 = A ++ B ++ B ∧ west.wordOf c 1 3 = B ++ A ++ A :=
  ⟨fun i => decide_eq_decide.2 (by omega), by decide +kernel, by decide +kernel⟩
theorem pair_32_64 : let c := fun i : Int => decide (1 ≤ i % 4)
    (∀ i, c (4 + i) = c i) ∧ west.wordOf c 0 4 = A ++ B ++ B ++ B ∧ west.wordOf c 1 4 = B ++ A ++ A ++ A :=
  ⟨fun i => decide_eq_decide.2 (by omega), by decide +kernel, by decide +kernel⟩
end DataWalls
