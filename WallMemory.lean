import TwelveSquareSpiral
/-
An infinite wall of the expanding spiral stores one arbitrary bit per block, for ever.

The clean wall is `... V V V ...`.  A joint replaces one `V` by `J0` (44 steps) on even laps and by
`J1` (76 steps) on odd laps.  Main result (`wall_memory`): for EVERY two-sided sequence
`c : Int → Bool` of blocks (`false`: `V`, `true`: joint; no gap between joints is needed) the wall
built from `c` reproduces itself every two laps, moved by (0, 4), and different sequences give
different walls (`wall_injective`, `read_even`).

A "lap" is one pass along a wall that is infinite in both directions.  `finite_pass` says which finite
box matters; finite starts are treated in `WallMemoryFinite`.  Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
namespace WallMemory
open Langton

/-! ## Words -/
def J0 : List Bool := [R,R,R,L,R,L,R,R,L,L,L,L,R,R,L,L,L,L,R,R,L,R,R,R,R,L,R,L,L,L,L,R,L,R,R,R,R,L,L,L,L,R,L,R]
def J1 : List Bool := [R,R,R,L,R,L,L,L,L,R,R,R,R,L,R,R,L,R,R,R,R,L,R,L,L,R,L,R,R,R,R,L,R,L,L,L,L,R,R,R,R,L,
  R,R,R,R,L,R,L,R,L,R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,L,R,R,R,R,L,L,R,L,R]
/-- the turns of a block `t` on an even (`e = false`) or odd (`e = true`) lap -/
def word (e t : Bool) : List Bool := if t then (if e then J1 else J0) else V
/-- length of a block along the wall, in squares -/
def wid (t : Bool) : Int := if t then 6 else 4

/-! ## Two-sided sums -/
def nsum (f : Int → Int) : Nat → Int
  | 0 => 0
  | n + 1 => nsum f n + f n
def msum (f : Int → Int) : Nat → Int
  | 0 => 0
  | n + 1 => msum f n + f (-(n : Int) - 1)
/-- `f 0 + ... + f (i - 1)`, and `-(f i + ... + f (-1))` for negative `i` -/
def isum (f : Int → Int) (i : Int) : Int := nsum f i.toNat - msum f (-i).toNat
theorem isum_zero (f) : isum f 0 = 0 := rfl
theorem isum_succ (f i) : isum f (i + 1) = isum f i + f i := by
  by_cases h : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have e1 : ((n : Int) + 1).toNat = n + 1 := by omega
    have e2 : (-((n : Int) + 1)).toNat = 0 := by omega
    have e3 : (-(n : Int)).toNat = 0 := by omega
    simp only [isum, e1, e2, e3, Int.toNat_natCast, nsum, msum]; omega
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i - 1 by omega)
    have hi : i = -(n : Int) - 1 := by omega
    subst hi
    have e1 : (-(n : Int) - 1 + 1).toNat = 0 := by omega
    have e2 : (-(-(n : Int) - 1 + 1)).toNat = n := by omega
    have e3 : (-(n : Int) - 1).toNat = 0 := by omega
    have e4 : (-(-(n : Int) - 1)).toNat = n + 1 := by omega
    simp only [isum, e1, e2, e3, e4, nsum, msum]; omega
theorem isum_lt {f : Int → Int} (hf : ∀ i, 1 ≤ f i) (i : Int) : ∀ n : Nat, isum f i + n ≤ isum f (i + n)
  | 0 => by simp
  | n + 1 => by
    have h1 := isum_lt hf i n
    have h2 := isum_succ f (i + n)
    have h3 := hf (i + n)
    rw [show i + ((n + 1 : Nat) : Int) = i + n + 1 by omega]; omega
theorem isum_mono {f : Int → Int} (hf : ∀ i, 1 ≤ f i) {i j : Int} (h : i ≤ j) :
    isum f i + (j - i) ≤ isum f j := by
  have := isum_lt hf i (j - i).toNat
  rw [show i + ((j - i).toNat : Int) = j by omega] at this; omega
theorem cross (f : Int → Int) (x : Int) : ∀ (n : Nat) (i : Int), isum f i ≤ x → x < isum f (i + n) →
    ∃ i, isum f i ≤ x ∧ x < isum f (i + 1)
  | 0, i, h1, h2 => by simp at h2; omega
  | n + 1, i, h1, h2 => by
    by_cases h : x < isum f (i + 1)
    · exact ⟨i, h1, h⟩
    · exact cross f x n (i + 1) (by omega) (by rw [show i + 1 + (n : Int) = i + ((n + 1 : Nat) : Int) by omega]; exact h2)
theorem locate {f : Int → Int} (hf : ∀ i, 1 ≤ f i) (x : Int) : ∃ i, isum f i ≤ x ∧ x < isum f (i + 1) := by
  have h1 := isum_mono hf (show -(x.natAbs : Int) ≤ 0 by omega)
  have h2 := isum_mono hf (show 0 ≤ (x.natAbs : Int) + 1 by omega)
  rw [isum_zero] at h1 h2
  exact cross f x (2 * x.natAbs + 1) (-(x.natAbs : Int)) (by omega)
    (by rw [show -(x.natAbs : Int) + ((2 * x.natAbs + 1 : Nat) : Int) = x.natAbs + 1 by omega]; omega)
theorem locate_unique {f : Int → Int} (hf : ∀ i, 1 ≤ f i) {x i j : Int} (h1 : isum f i ≤ x)
    (h2 : x < isum f (i + 1)) (h3 : isum f j ≤ x) (h4 : x < isum f (j + 1)) : i = j := by
  rcases Int.lt_trichotomy i j with h | h | h
  · have := isum_mono hf (show i + 1 ≤ j by omega); omega
  · exact h
  · have := isum_mono hf (show j + 1 ≤ i by omega); omega
theorem isum_congr {f g : Int → Int} {i : Int} (h : ∀ j, (0 ≤ j ∧ j < i) ∨ (i ≤ j ∧ j < 0) → f j = g j) :
    isum f i = isum g i := by
  have h1 : ∀ n : Nat, (n : Int) ≤ i → nsum f n = nsum g n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro hn; rw [nsum, nsum, ih (by omega), h n (by omega)]
  have h2 : ∀ n : Nat, (n : Int) ≤ -i → msum f n = msum g n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro hn; rw [msum, msum, ih (by omega), h (-(n : Int) - 1) (by omega)]
  have h3 : nsum f i.toNat = nsum g i.toNat := by
    by_cases hi : 0 ≤ i
    · exact h1 _ (by omega)
    · rw [show i.toNat = 0 by omega]; rfl
  have h4 : msum f (-i).toNat = msum g (-i).toNat := by
    by_cases hi : i ≤ 0
    · exact h2 _ (by omega)
    · rw [show (-i).toNat = 0 by omega]; rfl
  rw [isum, isum, h3, h4]

/-! ## Concatenation of `f lo, ..., f (lo + n - 1)` -/
def cat (f : Int → List Bool) (lo : Int) : Nat → List Bool
  | 0 => []
  | n + 1 => cat f lo n ++ f (lo + n)
theorem cat_add (f lo) (m : Nat) : ∀ n, cat f lo (m + n) = cat f lo m ++ cat f (lo + m) n
  | 0 => by simp [cat]
  | n + 1 => by
    rw [← Nat.add_assoc, cat, cat_add f lo m n, cat, List.append_assoc]
    congr 3; omega
theorem cat_nil {f : Int → List Bool} {lo : Int} : ∀ {n : Nat}, (∀ j, lo ≤ j → j < lo + n → f j = []) → cat f lo n = []
  | 0, _ => rfl
  | n + 1, h => by
    rw [cat, cat_nil fun j h1 h2 => h j h1 (by omega), h (lo + n) (by omega) (by omega)]; rfl
theorem cat_congr {f g : Int → List Bool} {lo lo' : Int} : ∀ {n : Nat},
    (∀ j : Nat, j < n → f (lo + j) = g (lo' + j)) → cat f lo n = cat g lo' n
  | 0, _ => rfl
  | n + 1, h => by rw [cat, cat, cat_congr fun j hj => h j (by omega), h n (by omega)]
theorem cat_sub {f : Int → List Bool} {lo lo' : Int} {n n' : Nat} (h1 : lo ≤ lo') (h2 : lo' + n' ≤ lo + n)
    (h : ∀ j, f j ≠ [] → lo' ≤ j ∧ j < lo' + n') : cat f lo n = cat f lo' n' := by
  have z : ∀ j, ¬ (lo' ≤ j ∧ j < lo' + n') → f j = [] := fun j hj => Classical.byContradiction fun k => hj (h j k)
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ lo' - lo by omega)
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (lo + n) - (lo' + n') by omega)
  rw [show n = p + (n' + q) by omega, cat_add, cat_add, show lo + p = lo' by omega,
    cat_nil (lo := lo) fun j _ _ => z j (by omega), cat_nil (lo := lo' + n') fun j _ _ => z j (by omega)]
  simp

theorem par_append (u v) : ∀ c, par c (u ++ v) = par (par c u) v := by
  induction u with
  | nil => intro c; rfl
  | cons b l ih => intro c; simp only [List.cons_append, par, ih]
theorem good_append (u v) : ∀ c, good c (u ++ v) = (good c u && good (par c u) v) := by
  induction u with
  | nil => intro c; simp [good, par]
  | cons b l ih => intro c; simp only [List.cons_append, par, good, ih, Bool.and_assoc]
theorem vl_shift (l u v a c) : vl (l.map (sh u v)) a c = vl l (a - u) (c - v) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨x, y, b⟩ := e
    simp only [List.map_cons, sh, vl_cons, ih]
    by_cases h : x = a - u ∧ y = c - v
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

/-! ## Visits of one block -/
/-- turns at square `(a, b)` made by block `t` when it starts at the origin, facing north -/
def v0 (e t : Bool) (a b : Int) : List Bool := vl (ev (word e t) 0 0 0 1) a b
theorem fin0 : ∀ e t, fin (word e t) 0 0 0 1 = (-wid t, 0, 0, 1) := by decide +kernel
theorem bnd : ∀ e t, ∀ q ∈ ev (word e t) 0 0 0 1, -wid t ≤ q.1 ∧ q.1 ≤ 1 ∧ -6 ≤ q.2.1 ∧ q.2.1 ≤ 0 := by
  decide +kernel
theorem v0_bnd {e t a b} (h : v0 e t a b ≠ []) : -wid t ≤ a ∧ a ≤ 1 ∧ -6 ≤ b ∧ b ≤ 0 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  simp only [v0, vl, List.mem_filterMap] at hx
  obtain ⟨q, h1, h2⟩ := hx
  have := bnd e t q h1
  by_cases h3 : q.1 = a ∧ q.2.1 = b
  · obtain ⟨rfl, rfl⟩ := h3; exact this
  · simp [h3] at h2

def odd (k : Int) : Bool := decide (k % 2 = 1)
/-- sideways shift of odd laps -/
def sx (k : Int) : Int := if odd k then 2 else 0
/-- x-coordinate of the start of block `i` (on even laps); the ant runs in direction -x -/
def X (c : Int → Bool) (i : Int) : Int := -isum (fun i => wid (c i)) i
theorem wid_bnd (t) : 4 ≤ wid t ∧ wid t ≤ 6 := by cases t <;> decide
theorem X_succ (c i) : X c (i + 1) = X c i - wid (c i) := by
  have := isum_succ (fun i => wid (c i)) i; simp only [X]; omega
/-- turns at `(a, b)` made by block `i` on lap `k` -/
def vis (c : Int → Bool) (k i a b : Int) : List Bool := v0 (odd k) (c i) (a - X c i - sx k) (b - 2 * k)
theorem X_mono (c) {i j : Int} (h : i ≤ j) : X c j + (j - i) ≤ X c i := by
  have := isum_mono (f := fun i => wid (c i)) (fun i => by have := wid_bnd (c i); omega) h
  simp only [X]; omega
theorem sx_bnd (k) : 0 ≤ sx k ∧ sx k ≤ 2 := by unfold sx; split <;> omega
theorem vis_bnd {c k i a b} (h : vis c k i a b ≠ []) :
    X c (i + 1) ≤ a ∧ a ≤ X c i + 3 ∧ b ≤ 2 * k ∧ 2 * k ≤ b + 6 := by
  have := v0_bnd h; have := X_succ c i; have := sx_bnd k; omega
def lo (a : Int) : Int := -(a.natAbs : Int) - 10
def hi (a : Int) : Int := (a.natAbs : Int) + 10
theorem vis_rng {c k i a b} (h : vis c k i a b ≠ []) : lo a ≤ i ∧ i < hi a := by
  have h1 := vis_bnd h
  have h0 : X c 0 = 0 := rfl
  constructor
  · apply Classical.byContradiction; intro hi'
    have := X_mono c (show i + 1 ≤ 0 by simp only [lo] at hi'; omega)
    simp only [lo] at hi'; omega
  · apply Classical.byContradiction; intro hi'
    have := X_mono c (show 0 ≤ i by simp only [hi] at hi'; omega)
    simp only [hi] at hi'; omega

/-! ## Boards -/
/-- all turns at `(a, b)` on lap `k`, in order -/
def lapv (c : Int → Bool) (k a b : Int) : List Bool := cat (fun i => vis c k i a b) (lo a) (hi a - lo a).toNat
theorem lapv_rng {c k a b} (h : lapv c k a b ≠ []) : b / 2 ≤ k ∧ k < b / 2 + 5 := by
  apply Classical.byContradiction; intro hk
  apply h; apply cat_nil; intro j _ _
  apply Classical.byContradiction; intro hj
  have := vis_bnd hj; omega
/-- **The wall before lap `k`**: start white everywhere, apply all turns of all laps before `k`.
Only laps from `b / 2` on can reach row `b`, so this is a finite computation at every square. -/
def wall (c : Int → Bool) (k a b : Int) : Bool :=
  par false (cat (fun k' => lapv c k' a b) (b / 2) (k - b / 2).toNat)

/-! ## The local computation: three neighbouring blocks, five laps -/
def loc (l t r : Bool) (u v j : Int) : List Bool :=
  v0 (odd j) l (u - wid l - sx j) (v - 2 * j) ++ (v0 (odd j) t (u - sx j) (v - 2 * j) ++
    v0 (odd j) r (u + wid t - sx j) (v - 2 * j))
def chk (l t r : Bool) (n v : Nat) : Bool :=
  !decide ((n : Int) < wid t) || good false (cat (loc l t r (-(n : Int)) v) ((v : Int) / 2) 5)
theorem chk_ok : ∀ l t r : Bool, ∀ n < 6, ∀ v < 4, chk l t r n v = true := by decide +kernel

theorem odd_add (m j : Int) : odd (2 * m + j) = odd j := by
  unfold odd; apply decide_eq_decide.2; omega
theorem sx_add (m j : Int) : sx (2 * m + j) = sx j := by rw [sx, odd_add]; rfl
theorem lapv_loc (c) {i a : Int} (m v j : Int) (h1 : X c (i + 1) < a) (h2 : a ≤ X c i) :
    lapv c (2 * m + j) a (4 * m + v) = loc (c (i - 1)) (c i) (c (i + 1)) (a - X c i) v j := by
  have e1 := X_succ c (i - 1)
  rw [show i - 1 + 1 = i by omega] at e1
  have e2 := X_succ c i
  have e3 := X_succ c (i + 1)
  have w1 := wid_bnd (c (i - 1)); have w2 := wid_bnd (c i); have w3 := wid_bnd (c (i + 1))
  have h : ∀ j', vis c (2 * m + j) j' a (4 * m + v) ≠ [] → i - 1 ≤ j' ∧ j' < i - 1 + (3 : Nat) := by
    intro j' hj
    have hb := vis_bnd hj
    constructor
    · apply Classical.byContradiction; intro h
      have := X_mono c (show j' + 1 ≤ i - 1 by omega); omega
    · apply Classical.byContradiction; intro h
      have := X_mono c (show i + 1 + 1 ≤ j' by omega); omega
  -- a window that contains both ranges
  have key : lapv c (2 * m + j) a (4 * m + v) = cat (fun i => vis c (2 * m + j) i a (4 * m + v)) (i - 1) 3 := by
    have hlo : lo a ≤ hi a := by simp only [lo, hi]; omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ hi a - lo a by omega)
    have s1 := cat_sub (f := fun i => vis c (2 * m + j) i a (4 * m + v)) (lo := lo a - i.natAbs - 1)
      (n := (hi a - lo a).toNat + 2 * i.natAbs + 10) (lo' := lo a) (n' := (hi a - lo a).toNat)
      (by omega) (by omega) (fun j hj => by have := vis_rng hj; omega)
    have s2 := cat_sub (f := fun i => vis c (2 * m + j) i a (4 * m + v)) (lo := lo a - i.natAbs - 1)
      (n := (hi a - lo a).toNat + 2 * i.natAbs + 10) (lo' := i - 1) (n' := 3)
      (by simp only [lo]; omega) (by simp only [lo, hi]; omega) h
    rw [lapv, ← s1, s2]
  rw [key]
  simp only [cat, vis, loc, odd_add, sx_add, List.nil_append, List.append_assoc]
  rw [show i - 1 + ((0 : Nat) : Int) = i - 1 by omega, show i - 1 + ((1 : Nat) : Int) = i by omega,
    show i - 1 + ((2 : Nat) : Int) = i + 1 by omega]
  congr 1
  · congr 1 <;> omega
  · congr 1 <;> congr 1 <;> omega

theorem wid_pos (c : Int → Bool) : ∀ i, 1 ≤ wid (c i) := fun i => by have := wid_bnd (c i); omega
theorem block_of (c) (a : Int) : ∃ i, X c (i + 1) < a ∧ a ≤ X c i := by
  obtain ⟨i, h1, h2⟩ := locate (wid_pos c) (-a)
  exact ⟨i, by simp only [X]; omega, by simp only [X]; omega⟩
theorem good5 (c) (a b : Int) : good false (cat (fun k => lapv c k a b) (b / 2) 5) = true := by
  obtain ⟨i, h1, h2⟩ := block_of c a
  have e := X_succ c i
  have w := wid_bnd (c i)
  have h := chk_ok (c (i - 1)) (c i) (c (i + 1)) (X c i - a).toNat (by omega) (b % 4).toNat (by omega)
  rw [chk, show ((X c i - a).toNat : Int) = X c i - a by omega, show ((b % 4).toNat : Int) = b % 4 by omega,
    decide_eq_true (show X c i - a < wid (c i) by omega)] at h
  simp only [Bool.not_true, Bool.false_or] at h
  rw [show -(X c i - a) = a - X c i by omega] at h
  rw [← h]; congr 1
  apply cat_congr; intro j _
  rw [← lapv_loc c (b / 4) (b % 4) _ h1 h2]
  congr 1 <;> omega
theorem good_all (c) (a b : Int) (n : Nat) : good false (cat (fun k => lapv c k a b) (b / 2) n) = true := by
  have h := good5 c a b
  by_cases hn : n ≤ 5
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm, cat_add, good_append, Bool.and_eq_true] at h; exact h.1
  · rw [cat_sub (lo' := b / 2) (n' := 5) (by omega) (by omega) (fun j hj => by have := lapv_rng hj; omega)]
    exact h
theorem wall_good (c k a b) : good (wall c k a b) (lapv c k a b) = true := by
  by_cases hk : b / 2 ≤ k
  · have h := good_all c a b ((k - b / 2).toNat + 1)
    rw [cat, good_append, Bool.and_eq_true, show b / 2 + ((k - b / 2).toNat : Int) = k by omega] at h
    exact h.2
  · rw [show lapv c k a b = [] from Classical.byContradiction fun h => hk (lapv_rng h).1]; rfl
theorem wall_succ (c k a b) : wall c (k + 1) a b = par (wall c k a b) (lapv c k a b) := by
  by_cases hk : b / 2 ≤ k
  · rw [wall, show (k + 1 - b / 2).toNat = (k - b / 2).toNat + 1 by omega, cat, par_append,
      show b / 2 + ((k - b / 2).toNat : Int) = k by omega]; rfl
  · rw [show lapv c k a b = [] from Classical.byContradiction fun h => hk (lapv_rng h).1,
      wall, wall, show (k + 1 - b / 2).toNat = 0 by omega, show (k - b / 2).toNat = 0 by omega]; rfl

/-! ## The ant at the start of block `i` on lap `k` -/
def part (c : Int → Bool) (k i a b : Int) : List Bool := cat (fun j => vis c k j a b) (lo a) (i - lo a).toNat
def S (c : Int → Bool) (k i : Int) : State :=
  { black := fun a b => par (wall c k a b) (part c k i a b), x := X c i + sx k, y := 2 * k, dx := 0, dy := 1 }
theorem part_succ (c k i a b) : part c k (i + 1) a b = part c k i a b ++ vis c k i a b := by
  by_cases h : lo a ≤ i
  · rw [part, show (i + 1 - lo a).toNat = (i - lo a).toNat + 1 by omega, cat,
      show lo a + ((i - lo a).toNat : Int) = i by omega]; rfl
  · rw [show vis c k i a b = [] from Classical.byContradiction fun g => h (vis_rng g).1,
      part, part, show (i + 1 - lo a).toNat = 0 by omega, show (i - lo a).toNat = 0 by omega]; rfl
theorem part_lo {c k i a b} (h : i ≤ lo a) : part c k i a b = [] := by
  rw [part, show (i - lo a).toNat = 0 by omega]; rfl
theorem part_hi {c k i a b} (h : hi a ≤ i) : part c k i a b = lapv c k a b := by
  have : lo a ≤ hi a := by simp only [lo, hi]; omega
  exact cat_sub (by omega) (by omega) (fun j hj => by have := vis_rng hj; omega)
theorem S_vis (c k i a b) : vl (evS (word (odd k) (c i)) (S c k i)) a b = vis c k i a b := by
  have h := ev_shift (word (odd k) (c i)) 0 0 0 1 (X c i + sx k) (2 * k)
  rw [Int.zero_add, Int.zero_add] at h
  have h' : evS (word (odd k) (c i)) (S c k i) = _ := h
  rw [h', vl_shift, vis, v0]; congr 1; omega
theorem S_foll (c k i) : foll (word (odd k) (c i)) (S c k i) := by
  apply foll_of_good; intro a b
  rw [S_vis]
  have h := wall_good c k a b
  have h1 : lapv c k a b = part c k (max (i + 1) (hi a)) a b := (part_hi (by omega)).symm
  have h2 : ∀ n : Nat, ∃ l, part c k (i + 1 + n) a b = part c k (i + 1) a b ++ l := by
    intro n; induction n with
    | zero => exact ⟨[], by simp⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨l ++ vis c k (i + 1 + n) a b, by
        rw [show i + 1 + ((n + 1 : Nat) : Int) = i + 1 + n + 1 by omega, part_succ, hl, List.append_assoc]⟩
  obtain ⟨l, hl⟩ := h2 (max (i + 1) (hi a) - (i + 1)).toNat
  rw [show i + 1 + ((max (i + 1) (hi a) - (i + 1)).toNat : Int) = max (i + 1) (hi a) by omega] at hl
  rw [h1, hl, part_succ, good_append, good_append, Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1.2
theorem S_run (c k i) : run (word (odd k) (c i)).length (S c k i) = S c k (i + 1) := by
  obtain ⟨h1, h2⟩ := good_of_foll _ _ (S_foll c k i)
  have h := fin_shift (word (odd k) (c i)) 0 0 0 1 (X c i + sx k) (2 * k)
  rw [Int.zero_add, Int.zero_add, fin0] at h
  have h3 : finS (word (odd k) (c i)) (S c k i) = _ := h
  rw [h3] at h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨hx, hy, hdx, hdy⟩ := h2
  have hb : (run (word (odd k) (c i)).length (S c k i)).black = (S c k (i + 1)).black := by
    funext a b
    rw [(h1 a b).2, S_vis]
    simp only [S]; rw [part_succ, par_append]
  have := X_succ c i
  generalize run (word (odd k) (c i)).length (S c k i) = z at *
  cases z; simp only [S] at *; simp only [State.mk.injEq]
  exact ⟨hb, by omega, by omega, hdx, hdy⟩

/-! ## The two-sided orbit of a lap -/
def len (c : Int → Bool) (k i : Int) : Int := (word (odd k) (c i)).length
/-- time at which block `i` starts on lap `k`; block 0 starts at time 0 -/
def time (c : Int → Bool) (k i : Int) : Int := isum (len c k) i
theorem len_pos (c k) : ∀ i, 1 ≤ len c k i := by
  intro i; unfold len; cases odd k <;> cases c i <;> decide
noncomputable def blk (c : Int → Bool) (k s : Int) : Int := Classical.choose (locate (len_pos c k) s)
theorem blk_spec (c k s) : time c k (blk c k s) ≤ s ∧ s < time c k (blk c k s + 1) :=
  Classical.choose_spec (locate (len_pos c k) s)
theorem blk_eq {c k s i} (h1 : time c k i ≤ s) (h2 : s < time c k (i + 1)) : blk c k s = i :=
  locate_unique (len_pos c k) (blk_spec c k s).1 (blk_spec c k s).2 h1 h2
/-- state of the ant at time `s` of lap `k` -/
noncomputable def orbit (c : Int → Bool) (k s : Int) : State :=
  run (s - time c k (blk c k s)).toNat (S c k (blk c k s))
theorem time_succ (c k i) : time c k (i + 1) = time c k i + len c k i := isum_succ _ _
theorem orbit_at (c k i) (n : Nat) (h : (n : Int) < len c k i) :
    orbit c k (time c k i + n) = run n (S c k i) := by
  have := time_succ c k i
  rw [orbit, blk_eq (i := i) (by omega) (by omega)]; congr 1; omega
theorem orbit_split (c k s) : ∃ (i : Int) (n : Nat), s = time c k i + n ∧ (n : Int) < len c k i :=
  ⟨blk c k s, (s - time c k (blk c k s)).toNat, by have := blk_spec c k s; omega, by
    have := blk_spec c k s; have := time_succ c k (blk c k s); omega⟩
theorem orbit_step (c k s) : orbit c k (s + 1) = step (orbit c k s) := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split c k s
  have h : step (orbit c k (time c k i + n)) = run (n + 1) (S c k i) := by
    rw [orbit_at c k i n hn, run_add]; rfl
  rw [h]
  by_cases h1 : ((n + 1 : Nat) : Int) < len c k i
  · rw [show time c k i + (n : Int) + 1 = time c k i + ((n + 1 : Nat) : Int) by omega, orbit_at c k i _ h1]
  · have h2 : n + 1 = (word (odd k) (c i)).length := by simp only [len] at hn h1; omega
    have h3 := time_succ c k i
    have h4 : time c k i + (n : Int) + 1 = time c k (i + 1) + ((0 : Nat) : Int) := by omega
    rw [h4, orbit_at c k (i + 1) 0 (by have := len_pos c k (i + 1); omega), h2, S_run]; rfl
theorem foll_get (w) : ∀ s n, foll w s → n < w.length →
    (run n s).black (run n s).x (run n s).y = w.getD n R := by
  induction w with
  | nil => intro s n _ h; simp at h
  | cons b w ih =>
    intro s n h hn
    cases n with
    | zero => simpa [run] using h.1
    | succ n => simpa [run] using ih (step s) n h.2 (by simpa using hn)
theorem untouched (w) : ∀ s n a c, foll w s → n ≤ w.length → vl (evS w s) a c = [] →
    (run n s).black a c = s.black a c := by
  induction w with
  | nil => intro s n a c _ hn _; have : n = 0 := by simpa using hn
           subst this; rfl
  | cons b w ih =>
    intro s n a c h hn hv
    cases n with
    | zero => rfl
    | succ n =>
      rw [evS_cons b w s h.1, vl_cons] at hv
      by_cases hz : s.x = a ∧ s.y = c
      · simp [hz] at hv
      · rw [ite_eq_right hz] at hv
        rw [run, ih (step s) n a c h.2 (by simpa using hn) hv, step_black, ite_eq_right hz]
theorem orbit_turn (c k i) (n : Nat) (h : n < (word (odd k) (c i)).length) :
    (orbit c k (time c k i + n)).black (orbit c k (time c k i + n)).x (orbit c k (time c k i + n)).y
      = (word (odd k) (c i)).getD n R := by
  rw [orbit_at c k i n (by simp only [len]; omega)]; exact foll_get _ _ _ (S_foll c k i) h
theorem orbit_black (c k i a b) (n : Nat) (h : (n : Int) < len c k i) (hv : vis c k i a b = []) :
    (orbit c k (time c k i + n)).black a b = par (wall c k a b) (part c k i a b) := by
  rw [orbit_at c k i n h, untouched _ _ _ a b (S_foll c k i) (by simp only [len] at h; omega) (by rw [S_vis]; exact hv)]
  rfl
theorem time_mono (c k) {i j : Int} (h : i ≤ j) : time c k i + (j - i) ≤ time c k j := isum_mono (len_pos c k) h
theorem orbit_early (c k a b s) (h : s < time c k (lo a)) : (orbit c k s).black a b = wall c k a b := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split c k s
  have hi : i < lo a := Classical.byContradiction fun g => by
    have := time_mono c k (show lo a ≤ i by omega); omega
  rw [orbit_black c k i a b n hn (Classical.byContradiction fun g => by have := vis_rng g; omega),
    part_lo (by omega)]; rfl
theorem orbit_late (c k a b s) (h : time c k (hi a) ≤ s) : (orbit c k s).black a b = wall c (k + 1) a b := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split c k s
  have hi' : hi a ≤ i := Classical.byContradiction fun g => by
    have := time_mono c k (show i + 1 ≤ hi a by omega); have := time_succ c k i; omega
  rw [orbit_black c k i a b n hn (Classical.byContradiction fun g => by have := vis_rng g; omega),
    part_hi (by omega), wall_succ]

/-! ## Two laps move everything by (0, 4) -/
theorem odd_two (k : Int) : odd (k + 2) = odd k := by unfold odd; apply decide_eq_decide.2; omega
theorem sx_two (k : Int) : sx (k + 2) = sx k := by rw [sx, odd_two]; rfl
theorem vis_two (c k i a b) : vis c (k + 2) i a b = vis c k i a (b - 4) := by
  rw [vis, vis, odd_two, sx_two]; congr 1; omega
theorem lapv_two (c k a b) : lapv c (k + 2) a b = lapv c k a (b - 4) := by
  simp only [lapv, vis_two]
theorem wall_two (c k a b) : wall c (k + 2) a b = wall c k a (b - 4) := by
  rw [wall, wall, show (k + 2 - b / 2).toNat = (k - (b - 4) / 2).toNat by omega]
  congr 1; apply cat_congr; intro j _
  rw [← lapv_two]; congr 1; omega
def up4 (s : State) : State :=
  { black := fun a b => s.black a (b - 4), x := s.x, y := s.y + 4, dx := s.dx, dy := s.dy }
theorem up4_step (s) : step (up4 s) = up4 (step s) := by
  have e2 : s.y + 4 - 4 = s.y := by omega
  simp only [step, up4, e2, State.mk.injEq, and_true, true_and]
  refine ⟨?_, by omega⟩
  funext a b
  by_cases h : a = s.x ∧ b = s.y + 4
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]
theorem up4_run : ∀ n s, run n (up4 s) = up4 (run n s)
  | 0, _ => rfl
  | n + 1, s => by rw [run, up4_step, up4_run n]; rfl
theorem S_two (c k i) : S c (k + 2) i = up4 (S c k i) := by
  simp only [S, up4, part, wall_two, vis_two, sx_two, State.mk.injEq, and_true, true_and]; omega
theorem time_two (c k) : time c (k + 2) = time c k := by
  have : len c (k + 2) = len c k := by funext i; simp only [len, odd_two]
  funext i; rw [time, this]; rfl
theorem orbit_two (c k s) : orbit c (k + 2) s = up4 (orbit c k s) := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split c k s
  rw [orbit_at c k i n hn, ← up4_run, ← S_two, ← time_two c k, orbit_at c (k + 2) i n (by rw [len, odd_two]; exact hn)]

theorem wall_white (c k a b) (h : 2 * k ≤ b) : wall c k a b = false := by
  rw [wall, show (k - b / 2).toNat = 0 by omega]; rfl

/-! ## Reading the bits, and injectivity -/
theorem wall_loc (c) {i a : Int} (m r n : Int) (h1 : X c (i + 1) < a) (h2 : a ≤ X c i) :
    wall c (2 * m + n) a (4 * m + r) =
      par false (cat (loc (c (i - 1)) (c i) (c (i + 1)) (a - X c i) r) (r / 2) (n - r / 2).toNat) := by
  rw [wall, show (2 * m + n - (4 * m + r) / 2).toNat = (n - r / 2).toNat by omega]
  congr 1; apply cat_congr; intro j _
  rw [← lapv_loc c m r _ h1 h2]; congr 1; omega
/-- **Reading bit `i` before an even lap**: one square of the wall, 2 behind the start of block `i`,
4 rows below, is white exactly if the block is a joint. -/
theorem read_even (c m i) : wall c (2 * m) (X c i - 2) (4 * m - 4) = !c i := by
  have h := X_succ c i; have w := wid_bnd (c i)
  have := wall_loc c (i := i) (a := X c i - 2) (m - 1) 0 2 (by omega) (by omega)
  rw [show 2 * (m - 1) + 2 = 2 * m by omega, show 4 * (m - 1) + 0 = 4 * m - 4 by omega,
    show X c i - 2 - X c i = -2 by omega] at this
  rw [this]; generalize c (i - 1) = l; generalize c i = t; generalize c (i + 1) = r
  revert l t r; decide +kernel
/-- the same before an odd lap -/
theorem read_odd (c m i) : wall c (2 * m + 1) (X c i - 2) (4 * m - 3) = c i := by
  have h := X_succ c i; have w := wid_bnd (c i)
  have := wall_loc c (i := i) (a := X c i - 2) (m - 1) 1 3 (by omega) (by omega)
  rw [show 2 * (m - 1) + 3 = 2 * m + 1 by omega, show 4 * (m - 1) + 1 = 4 * m - 3 by omega,
    show X c i - 2 - X c i = -2 by omega] at this
  rw [this]; generalize c (i - 1) = l; generalize c i = t; generalize c (i + 1) = r
  revert l t r; decide +kernel
/-- reading a block from its far end -/
theorem read_even' (c m i) : wall c (2 * m) (X c (i + 1) + 4) (4 * m - 2) = c i := by
  have h := X_succ c i; have w := wid_bnd (c i)
  have := wall_loc c (i := i) (a := X c (i + 1) + 4) (m - 1) 2 2 (by omega) (by omega)
  rw [show 2 * (m - 1) + 2 = 2 * m by omega, show 4 * (m - 1) + 2 = 4 * m - 2 by omega,
    show X c (i + 1) + 4 - X c i = 4 - wid (c i) by omega] at this
  rw [this]; generalize c (i - 1) = l; generalize c i = t; generalize c (i + 1) = r
  revert l t r; decide +kernel
theorem read_odd' (c m i) : wall c (2 * m + 1) (X c (i + 1) + 4) (4 * m) = !c i := by
  have h := X_succ c i; have w := wid_bnd (c i)
  have := wall_loc c (i := i) (a := X c (i + 1) + 4) m 0 1 (by omega) (by omega)
  rw [show 4 * m + 0 = 4 * m by omega, show X c (i + 1) + 4 - X c i = 4 - wid (c i) by omega] at this
  rw [this]; generalize c (i - 1) = l; generalize c i = t; generalize c (i + 1) = r
  revert l t r; decide +kernel

/-- induction outward from block 0 -/
theorem outward {c c' : Int → Bool}
    (h1 : ∀ i, 0 ≤ i → (∀ j, 0 ≤ j → j < i → c j = c' j) → c i = c' i)
    (h2 : ∀ i, i < 0 → (∀ j, i < j → j < 0 → c j = c' j) → c i = c' i) : c = c' := by
  have a : ∀ n : Nat, ∀ j : Int, 0 ≤ j → j < n → c j = c' j := by
    intro n; induction n with
    | zero => intro j _ _; omega
    | succ n ih =>
      intro j p q
      by_cases h : j < n
      · exact ih j p h
      · exact h1 j p fun j' p' q' => ih j' p' (by omega)
  have b : ∀ n : Nat, ∀ j : Int, j < 0 → -(n : Int) ≤ j → c j = c' j := by
    intro n; induction n with
    | zero => intro j _ _; omega
    | succ n ih =>
      intro j p q
      by_cases h : -(n : Int) ≤ j
      · exact ih j p h
      · exact h2 j p fun j' p' q' => ih j' q' (by omega)
  funext i
  by_cases hi : 0 ≤ i
  · exact a (i.toNat + 1) i hi (by omega)
  · exact b (-i).toNat i (by omega) (by omega)

/-- **Different bit sequences give different walls**, before every lap. -/
theorem wall_injective {c c' : Int → Bool} (k : Int) (h : ∀ a b, wall c k a b = wall c' k a b) : c = c' := by
  apply outward
  · intro i hi hj
    have hx : X c i = X c' i := by
      rw [X, X, isum_congr fun j hj' => by rw [hj j (by omega) (by omega)]]
    by_cases hk : k % 2 = 0
    · have e1 := read_even c (k / 2) i; have e2 := read_even c' (k / 2) i
      rw [hx, show 2 * (k / 2) = k by omega, h] at e1
      rw [show 2 * (k / 2) = k by omega, e1] at e2; simpa using e2
    · have e1 := read_odd c (k / 2) i; have e2 := read_odd c' (k / 2) i
      rw [hx, show 2 * (k / 2) + 1 = k by omega, h] at e1
      rw [show 2 * (k / 2) + 1 = k by omega, e1] at e2; exact e2
  · intro i hi hj
    have hx : X c (i + 1) = X c' (i + 1) := by
      rw [X, X, isum_congr fun j hj' => by rw [hj j (by omega) (by omega)]]
    by_cases hk : k % 2 = 0
    · have e1 := read_even' c (k / 2) i; have e2 := read_even' c' (k / 2) i
      rw [hx, show 2 * (k / 2) = k by omega, h] at e1
      rw [show 2 * (k / 2) = k by omega, e1] at e2; exact e2
    · have e1 := read_odd' c (k / 2) i; have e2 := read_odd' c' (k / 2) i
      rw [hx, show 2 * (k / 2) + 1 = k by omega, h] at e1
      rw [show 2 * (k / 2) + 1 = k by omega, e1] at e2; simpa using e2

/-! ## Main theorem -/
/-- **An infinite wall is a memory.**  For every two-sided bit sequence `c` (block `i` is the clean
`V` if `c i = false` and a joint if `c i = true`; joints may be adjacent) and every lap `k`:
1. `orbit c k` is a complete two-sided trajectory of Langton's ant;
2. at time `time c k i` the ant enters block `i` at `(X c i + sx k, 2k)`, facing north
   (the wall runs in direction -x, its outside is +y);
3. in block `i` it makes the turns of `V`, or, if `c i = true`, those of `J0` (`k` even) or `J1` (`k` odd);
4. every square has at all early times the colour given by `wall c k`,
5. and at all late times the colour given by `wall c (k + 1)`, the board that the next lap finds;
6. rows from `2k` on are white before lap `k`;
7. two laps later the board is the same, moved by (0, 4), and so is the whole trajectory. -/
theorem wall_memory (c : Int → Bool) (k : Int) :
    (∀ s, orbit c k (s + 1) = step (orbit c k s)) ∧
    (∀ i, (orbit c k (time c k i)).x = X c i + sx k ∧ (orbit c k (time c k i)).y = 2 * k ∧
      (orbit c k (time c k i)).dx = 0 ∧ (orbit c k (time c k i)).dy = 1) ∧
    (∀ (i : Int) (n : Nat), n < (word (odd k) (c i)).length →
      (orbit c k (time c k i + n)).black (orbit c k (time c k i + n)).x (orbit c k (time c k i + n)).y
        = (word (odd k) (c i)).getD n R) ∧
    (∀ a b, ∃ T, ∀ s, s ≤ T → (orbit c k s).black a b = wall c k a b) ∧
    (∀ a b, ∃ T, ∀ s, T ≤ s → (orbit c k s).black a b = wall c (k + 1) a b) ∧
    (∀ a b, 2 * k ≤ b → wall c k a b = false) ∧
    (∀ a b, wall c (k + 2) a b = wall c k a (b - 4)) ∧
    (∀ s, orbit c (k + 2) s = up4 (orbit c k s)) := by
  refine ⟨orbit_step c k, fun i => ?_, orbit_turn c k, fun a b => ⟨time c k (lo a) - 1, fun s hs =>
    orbit_early c k a b s (by omega)⟩, fun a b => ⟨time c k (hi a), orbit_late c k a b⟩, wall_white c k,
    wall_two c k, orbit_two c k⟩
  have h := orbit_at c k i 0 (by have := len_pos c k i; omega)
  rw [show time c k i + ((0 : Nat) : Int) = time c k i by omega] at h
  rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- An infinite wall can hold any infinite bit sequence: an injective map from sequences to boards,
each of which comes back after every two laps, moved by (0, 4), with a complete trajectory between. -/
theorem infinite_memory : ∃ (W : (Int → Bool) → Nat → Int → Int → Bool) (o : (Int → Bool) → Nat → Int → State),
    (∀ c c' k, W c k = W c' k → c = c') ∧
    ∀ c k, (∀ s, o c k (s + 1) = step (o c k s)) ∧
      (∀ a b, ∃ T, ∀ s, s ≤ T → (o c k s).black a b = W c k a b) ∧
      (∀ a b, ∃ T, ∀ s, T ≤ s → (o c k s).black a b = W c (k + 1) a b) ∧
      (∀ a b, 2 * (k : Int) ≤ b → W c k a b = false) ∧
      (∀ a b, W c (k + 2) a b = W c k a (b - 4)) := by
  refine ⟨fun c k => wall c k, fun c k => orbit c k, fun c c' k h => wall_injective k fun a b =>
    congrFun (congrFun h a) b, fun c k => ?_⟩
  obtain ⟨h1, _, _, h4, h5, h6, h7, _⟩ := wall_memory c k
  exact ⟨h1, h4, h5, h6, h7⟩

/-! ## One joint, spelled out -/
def one (i : Int) : Bool := decide (i = 0)
/-- the joint word of lap `k` -/
def joint (k : Int) : List Bool := if odd k then J1 else J0
/-- the turns `... V V V (joint k) V V V ...`, the joint starting at time 0 -/
def oneTurn (k s : Int) : Bool :=
  if s < 0 then V.getD (s % 32).toNat R
  else if s < (joint k).length then (joint k).getD s.toNat R
  else V.getD ((s - (joint k).length) % 32).toNat R
theorem one_len (k i) : len one k i = if i = 0 then ((joint k).length : Int) else 32 := by
  by_cases h : i = 0
  · subst h; simp only [len, word, one, joint, decide_true, ite_true]
  · simp [len, word, one, h]; rfl
theorem one_time_neg (k) : ∀ n : Nat, time one k (-(n : Int)) = -32 * n
  | 0 => rfl
  | n + 1 => by
    have h := time_succ one k (-((n + 1 : Nat) : Int))
    rw [show -((n + 1 : Nat) : Int) + 1 = -(n : Int) by omega, one_time_neg k n, one_len, ite_eq_right (by omega)] at h
    omega
theorem one_time_pos (k) : ∀ n : Nat, time one k ((n : Int) + 1) = (joint k).length + 32 * n
  | 0 => by
    have h := time_succ one k 0
    rw [one_len, ite_eq_left rfl, show time one k 0 = 0 from rfl] at h
    simpa using h
  | n + 1 => by
    have h := time_succ one k ((n : Int) + 1)
    rw [one_time_pos k n, one_len, ite_eq_right (by omega)] at h
    rw [show ((n + 1 : Nat) : Int) + 1 = (n : Int) + 1 + 1 by omega, h]; omega
/-- **One joint** in an otherwise clean infinite wall: the turns on lap `k` are
`... V V V J0 V V V ...` (`k` even) or `... V V V J1 V V V ...` (`k` odd).  The board statements are
those of `wall_memory one k`. -/
theorem one_joint (k s) : (orbit one k s).black (orbit one k s).x (orbit one k s).y = oneTurn k s := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split one k s
  have hn' := hn
  rw [orbit_turn one k i n (by simp only [len] at hn; omega)]
  rw [one_len] at hn
  rcases Int.lt_trichotomy i 0 with h | h | h
  · rw [ite_eq_right (by omega)] at hn
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    have ht := one_time_neg k m
    rw [show -(m : Int) = i by omega] at ht
    rw [oneTurn, ite_eq_left (by omega), show ((time one k i + (n : Int)) % 32).toNat = n by omega]
    simp [word, one, show i ≠ 0 by omega]
  · subst h
    rw [ite_eq_left rfl] at hn
    rw [show time one k 0 = 0 from rfl, oneTurn, ite_eq_right (by omega), ite_eq_left (by omega),
      show (0 + (n : Int)).toNat = n by omega]; rfl
  · rw [ite_eq_right (by omega)] at hn
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - 1 by omega)
    have ht := one_time_pos k m
    rw [show (m : Int) + 1 = i by omega] at ht
    rw [oneTurn, ite_eq_right (by omega), ite_eq_right (by omega),
      show ((time one k i + (n : Int) - (joint k).length) % 32).toNat = n by omega]
    simp [word, one, show i ≠ 0 by omega]

/-! ## Finite pieces: a pass over blocks `i .. i + n - 1` on any board that agrees locally -/
theorem agree (w : List Bool) (s z : State) (h : foll w z) (hp : s.x = z.x ∧ s.y = z.y ∧ s.dx = z.dx ∧ s.dy = z.dy)
    (hb : ∀ a b, vl (evS w z) a b ≠ [] → s.black a b = z.black a b) :
    ((run w.length s).x = (run w.length z).x ∧ (run w.length s).y = (run w.length z).y ∧
      (run w.length s).dx = (run w.length z).dx ∧ (run w.length s).dy = (run w.length z).dy) ∧
    ∀ a b, (s.black a b = z.black a b → (run w.length s).black a b = (run w.length z).black a b) ∧
      (vl (evS w z) a b = [] → (run w.length s).black a b = s.black a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have he : evS w s = evS w z := by rw [evS, evS, h1, h2, h3, h4]
  have hf : finS w s = finS w z := by rw [finS, finS, h1, h2, h3, h4]
  obtain ⟨z1, z2⟩ := good_of_foll w z h
  have hs : foll w s := by
    apply foll_of_good; intro a b; rw [he]
    by_cases hv : vl (evS w z) a b = []
    · rw [hv]; rfl
    · rw [hb a b hv]; exact (z1 a b).1
  obtain ⟨s1, s2⟩ := good_of_foll w s hs
  rw [hf, ← z2] at s2
  simp only [Prod.mk.injEq] at s2
  refine ⟨s2, fun a b => ⟨fun g => ?_, fun g => ?_⟩⟩
  · rw [(s1 a b).2, (z1 a b).2, he, g]
  · rw [(s1 a b).2, he, g]; rfl
/-- **Finite version.**  Let the ant stand at the start of block `i` on any board which agrees with the
board of the infinite wall in the finite box `X c (i + n) ≤ x ≤ X c i + 3`, `2k - 6 ≤ y ≤ 2k`.  Then after
the time of `n` blocks it stands at the start of block `i + n`; in the box the board again agrees with
the one of the infinite wall, and outside the box nothing has changed. -/
theorem finite_pass (c : Int → Bool) (k i : Int) (s : State) : ∀ n : Nat,
    (s.x = X c i + sx k ∧ s.y = 2 * k ∧ s.dx = 0 ∧ s.dy = 1) →
    (∀ a b, X c (i + n) ≤ a → a ≤ X c i + 3 → 2 * k - 6 ≤ b → b ≤ 2 * k → s.black a b = (S c k i).black a b) →
    let z := run (time c k (i + n) - time c k i).toNat s
    (z.x = X c (i + n) + sx k ∧ z.y = 2 * k ∧ z.dx = 0 ∧ z.dy = 1) ∧
    (∀ a b, s.black a b = (S c k i).black a b → z.black a b = (S c k (i + n)).black a b) ∧
    (∀ a b, ¬ (X c (i + n) ≤ a ∧ a ≤ X c i + 3 ∧ 2 * k - 6 ≤ b ∧ b ≤ 2 * k) → z.black a b = s.black a b)
  | 0, hp, hb => by
    rw [show i + ((0 : Nat) : Int) = i by omega, show (time c k i - time c k i).toNat = 0 by omega]
    exact ⟨hp, fun _ _ h => h, fun _ _ _ => rfl⟩
  | n + 1, hp, hb => by
    have x1 := X_succ c (i + n); have w1 := wid_bnd (c (i + n))
    have m1 := X_mono c (show i ≤ i + n by omega)
    have t1 := time_succ c k (i + n); have t2 := time_mono c k (show i ≤ i + n by omega)
    have ih := finite_pass c k i s n hp (fun a b h1 h2 h3 h4 => hb a b (by
      rw [show i + ((n + 1 : Nat) : Int) = i + n + 1 by omega]; omega) h2 h3 h4)
    dsimp only at ih ⊢
    rw [show i + ((n + 1 : Nat) : Int) = i + n + 1 by omega] at hb ⊢
    rw [show (time c k (i + n + 1) - time c k i).toNat = (time c k (i + n) - time c k i).toNat
      + (word (odd k) (c (i + n))).length by simp only [len] at t1; omega, run_add]
    generalize run (time c k (i + n) - time c k i).toNat s = z at ih ⊢
    obtain ⟨p1, p2, p3⟩ := ih
    have box : ∀ a b, vis c k (i + n) a b ≠ [] →
        X c (i + n + 1) ≤ a ∧ a ≤ X c i + 3 ∧ 2 * k - 6 ≤ b ∧ b ≤ 2 * k := by
      intro a b h; have := vis_bnd h; omega
    have ag := agree (word (odd k) (c (i + n))) z (S c k (i + n)) (S_foll c k (i + n)) p1 (fun a b h => by
      rw [S_vis] at h
      obtain ⟨b1, b2, b3, b4⟩ := box a b h
      exact p2 a b (hb a b b1 b2 b3 b4))
    rw [S_run] at ag
    refine ⟨ag.1, fun a b h => (ag.2 a b).1 (p2 a b h), fun a b h => ?_⟩
    rw [(ag.2 a b).2 (by rw [S_vis]; exact Classical.byContradiction fun g => h (box a b g)),
      p3 a b (by omega)]
end WallMemory
