import WallMemoryFinite
/-
A joint in an infinite wall of the expanding spiral that moves along the wall for ever.

The clean wall is `... V V V ...` (`V`: 32 steps, 4 squares).  Here one block is replaced by `M0`
(62 steps) on even laps and by `M1` (134 steps) on odd laps; the wall behind it lies one row lower.
Main result (`moving_joint`): this wall reproduces itself every two laps, moved by exactly `(-4, 4)`.
The wall runs in direction `-x` and grows in direction `+y`, so the joint moves along the wall, with the ant,
4 squares every two laps; outside a diagonal strip the board is that of a clean wall on every lap.
The fixed joints of `WallMemory` move by `(0, 4)`; `really_moves` says that this joint does not.
A lap is one pass along a wall that is infinite in both directions; `MovingJointFinite` has a finite start.
Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
namespace MovingJoint
open Langton WallMemory

def M0 : List Bool :=
  [R,R,R,L,R,L,R,R,L,R,R,R,R,L,L,L,L,R,L,R,R,R,R,L,R,R,R,R,L,L,L,L,R,L,R,L,L,L,L,R,R,R,R,L,R,L,L,L,L,R,
   L,R,R,R,R,L,L,L,L,R,L,R]
def M1 : List Bool :=
  [R,R,R,L,R,L,L,L,L,R,R,R,R,L,R,R,L,R,R,R,R,L,R,L,R,R,R,R,L,R,L,L,L,L,R,R,R,R,L,R,R,R,R,L,R,L,L,L,L,R,
   R,R,R,L,R,R,R,R,L,R,L,R,L,R,R,R,R,L,R,L,L,L,L,R,R,R,R,L,R,R,L,R,R,R,R,L,L,L,L,R,L,R,R,R,R,L,R,R,R,R,
   L,L,L,L,R,L,R,L,L,L,L,R,R,R,R,L,R,L,L,L,L,R,L,R,R,R,R,L,L,L,L,R,L,R]
/-! ## Words and positions

Block `0` is the joint, blocks `i < 0` are the clean `V`s before it, blocks `i > 0` the clean `V`s after it. -/
def Mj (e : Bool) : List Bool := if e then M1 else M0
/-- the turns of block `i` on an even (`e = false`) or odd (`e = true`) lap -/
def wd (e : Bool) (i : Int) : List Bool := if i = 0 then Mj e else V
def e2 (e : Bool) : Int := if e then 2 else 0
/-- where block `i` starts on lap `0` (`e = false`) or `1` (`e = true`).  Behind the joint (`i > 0`)
the wall lies one row lower. -/
def px (e : Bool) (i : Int) : Int := if i ≤ 0 then -4 * i + e2 e else -4 * i - 5 - e2 e
def py (e : Bool) (i : Int) : Int := if i ≤ 0 then e2 e else e2 e - 1
theorem wd0 (e) : wd e 0 = Mj e := rfl
theorem wdV {e i} (h : i ≠ 0) : wd e i = V := ite_eq_right h
theorem e2_bnd (e) : e2 e = 0 ∨ e2 e = 2 := by cases e <;> decide
theorem px_le {e i} (h : i ≤ 0) : px e i = -4 * i + e2 e := ite_eq_left h
theorem px_gt {e i} (h : 0 < i) : px e i = -4 * i - 5 - e2 e := ite_eq_right (by omega)
theorem py_le {e i} (h : i ≤ 0) : py e i = e2 e := ite_eq_left h
theorem py_gt {e i} (h : 0 < i) : py e i = e2 e - 1 := ite_eq_right (by omega)
theorem finV : fin V 0 0 0 1 = (-4, 0, 0, 1) := by decide +kernel
theorem finM : ∀ e, fin (Mj e) 0 0 0 1 = (-9 - 2 * e2 e, -1, 0, 1) := by decide +kernel
theorem bndV : ∀ q ∈ ev V 0 0 0 1, -4 ≤ q.1 ∧ q.1 ≤ 1 ∧ -4 ≤ q.2.1 ∧ q.2.1 ≤ 0 := by decide +kernel
theorem bndM : ∀ e, ∀ q ∈ ev (Mj e) 0 0 0 1, -13 ≤ q.1 ∧ q.1 ≤ 1 ∧ -6 ≤ q.2.1 ∧ q.2.1 ≤ 0 := by decide +kernel
theorem fin_wd (e i) : fin (wd e i) 0 0 0 1 = (px e (i + 1) - px e i, py e (i + 1) - py e i, 0, 1) := by
  rcases Int.lt_trichotomy i 0 with h | h | h
  · rw [wdV (by omega), finV, px_le (by omega), px_le (by omega), py_le (by omega), py_le (by omega)]
    simp only [Prod.mk.injEq, and_true]; omega
  · subst h
    rw [wd0, finM, px_gt (by omega), px_le (by omega), py_gt (by omega), py_le (by omega)]
    simp only [Prod.mk.injEq, and_true]; omega
  · rw [wdV (by omega), finV, px_gt (by omega), px_gt (by omega), py_gt (by omega), py_gt (by omega)]
    simp only [Prod.mk.injEq, and_true]; omega

/-- turns at square `(u, v)` made by block `i` on lap `0` or `1` -/
def vis0 (e : Bool) (i u v : Int) : List Bool := vl (ev (wd e i) 0 0 0 1) (u - px e i) (v - py e i)
theorem vl_mem {l : List Ev} {a b : Int} (h : vl l a b ≠ []) : ∃ q ∈ l, q.1 = a ∧ q.2.1 = b := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  simp only [vl, List.mem_filterMap] at hx
  obtain ⟨q, h1, h2⟩ := hx
  by_cases h3 : q.1 = a ∧ q.2.1 = b
  · exact ⟨q, h1, h3⟩
  · simp [h3] at h2
theorem vis0_neg {e i u v} (hi : i < 0) (h : vis0 e i u v ≠ []) :
    -4 * i + e2 e - 4 ≤ u ∧ u ≤ -4 * i + e2 e + 1 ∧ e2 e - 4 ≤ v ∧ v ≤ e2 e := by
  rw [vis0, wdV (by omega), px_le (by omega), py_le (by omega)] at h
  obtain ⟨q, h1, h2, h3⟩ := vl_mem h
  have := bndV q h1; omega
theorem vis0_zero {e u v} (h : vis0 e 0 u v ≠ []) :
    e2 e - 13 ≤ u ∧ u ≤ e2 e + 1 ∧ e2 e - 6 ≤ v ∧ v ≤ e2 e := by
  rw [vis0, wd0, px_le (by omega), py_le (by omega)] at h
  obtain ⟨q, h1, h2, h3⟩ := vl_mem h
  have := bndM e q h1; omega
theorem vis0_pos {e i u v} (hi : 0 < i) (h : vis0 e i u v ≠ []) :
    -4 * i - 9 - e2 e ≤ u ∧ u ≤ -4 * i - 4 - e2 e ∧ e2 e - 5 ≤ v ∧ v ≤ e2 e - 1 := by
  rw [vis0, wdV (by omega), px_gt (by omega), py_gt (by omega)] at h
  obtain ⟨q, h1, h2, h3⟩ := vl_mem h
  have := bndV q h1; omega
def lo (u : Int) : Int := -((u.natAbs / 4 : Nat) : Int) - 2
def hi (u : Int) : Int := ((u.natAbs / 4 : Nat) : Int) + 2
theorem lo_le (u) : lo u ≤ hi u := by simp only [lo, hi]; omega
theorem vis0_rng {e i u v} (h : vis0 e i u v ≠ []) : lo u ≤ i ∧ i < hi u := by
  have he := e2_bnd e
  simp only [lo, hi]
  rcases Int.lt_trichotomy i 0 with g | g | g
  · have := vis0_neg g h; omega
  · omega
  · have := vis0_pos g h; omega
theorem vis0_row {e i u v} (h : vis0 e i u v ≠ []) : e2 e - 6 ≤ v ∧ v ≤ e2 e := by
  rcases Int.lt_trichotomy i 0 with g | g | g
  · have := vis0_neg g h; omega
  · subst g; have := vis0_zero h; omega
  · have := vis0_pos g h; omega
theorem odd_e2 (k : Int) : 2 * k = 4 * (k / 2) + e2 (odd k) := by
  unfold odd e2; by_cases h : k % 2 = 1
  · rw [decide_eq_true h, ite_eq_left rfl]; omega
  · rw [decide_eq_false h, ite_eq_right (by decide)]; omega

/-! ## Laps: two laps move the whole picture, joint included, by `(-4, 4)` -/
/-- turns at `(a, b)` made by block `i` on lap `k` -/
def vis (k i a b : Int) : List Bool := vis0 (odd k) i (a + 4 * (k / 2)) (b - 4 * (k / 2))
/-- all turns at `(u, v)` on lap `0` or `1`, in order -/
def lapv0 (e : Bool) (u v : Int) : List Bool := cat (fun i => vis0 e i u v) (lo u) (hi u - lo u).toNat
/-- all turns at `(a, b)` on lap `k`, in order -/
def lapv (k a b : Int) : List Bool := lapv0 (odd k) (a + 4 * (k / 2)) (b - 4 * (k / 2))
theorem lapv_rng {k a b} (h : lapv k a b ≠ []) : b / 2 ≤ k ∧ k < b / 2 + 4 := by
  apply Classical.byContradiction; intro hk
  apply h; apply cat_nil; intro j _ _
  apply Classical.byContradiction; intro hj
  have := vis0_row hj; have := odd_e2 k; have := e2_bnd (odd k); omega
theorem lapv_row {k a b} (h : lapv k a b ≠ []) : b ≤ 2 * k := by
  apply Classical.byContradiction; intro hk
  apply h; apply cat_nil; intro j _ _
  apply Classical.byContradiction; intro hj
  have := vis0_row hj; have := odd_e2 k; omega
theorem odd_add (k m : Int) : odd (k + 2 * m) = odd k := by unfold odd; apply decide_eq_decide.2; omega
theorem vis_add (k m i a b) : vis (k + 2 * m) i a b = vis k i (a + 4 * m) (b - 4 * m) := by
  rw [vis, vis, odd_add]; congr 1 <;> omega
theorem lapv_add (k m a b) : lapv (k + 2 * m) a b = lapv k (a + 4 * m) (b - 4 * m) := by
  rw [lapv, lapv, odd_add]; congr 1 <;> omega
/-- **The board before lap `k`**: start white everywhere, apply all turns of all laps before `k`.
Only laps from `b / 2` on can reach row `b`, so this is a finite computation at every square. -/
def wall (k a b : Int) : Bool := par false (cat (fun k' => lapv k' a b) (b / 2) (k - b / 2).toNat)

/-! ## Away from the joint the turns are those of clean walls

`WallMemory.lapv clean k` is the clean wall `V^inf`.  To the right of the diagonal strip
`-20 < a + b < 6` the turns are the same; to the left they are those of the clean wall moved by `(-5, -1)`. -/
theorem clean_vis (k j a b) : WallMemory.vis clean k j a b = vl (ev V 0 0 0 1) (a + 4 * j - sx k) (b - 2 * k) := by
  rw [WallMemory.vis, X_clean]
  show vl (ev V 0 0 0 1) _ _ = _
  congr 1; omega
theorem sx_e2 (k) : sx k = e2 (odd k) := rfl
theorem clean_vis_bnd {k j a b} (h : WallMemory.vis clean k j a b ≠ []) :
    -4 * j + e2 (odd k) - 4 ≤ a ∧ a ≤ -4 * j + e2 (odd k) + 1 ∧ 2 * k - 4 ≤ b ∧ b ≤ 2 * k := by
  rw [clean_vis] at h
  obtain ⟨q, h1, h2, h3⟩ := vl_mem h
  have := bndV q h1; rw [sx_e2] at h2; omega
theorem nil_eq {x y : List Bool} (h1 : ¬ x ≠ []) (h2 : ¬ y ≠ []) : x = y := by
  rw [Classical.not_not.1 h1, Classical.not_not.1 h2]
/-- a cat over all blocks may be taken over any large range -/
theorem lapv_big (k a b) (B : Nat) (hB : a.natAbs + 4 * k.natAbs + 10 ≤ B) :
    lapv k a b = cat (fun i => vis k i a b) (-(B : Int)) (2 * B) := by
  have hl := lo_le (a + 4 * (k / 2))
  symm; apply cat_sub
  · simp only [lo]; omega
  · simp only [lo, hi]; omega
  · intro j hj; have := vis0_rng hj; omega
theorem clean_big (k a b) (s : Int) (B : Nat) (hB : a.natAbs + 4 * k.natAbs + 100 ≤ B) (hs : s.natAbs ≤ k.natAbs + 1) :
    WallMemory.lapv clean k a b = cat (fun i => WallMemory.vis clean k i a b) (-(B : Int) + s) (2 * B) := by
  symm; apply cat_sub
  · simp only [WallMemory.lo]; omega
  · simp only [WallMemory.lo, WallMemory.hi]; omega
  · intro j hj; have := WallMemory.vis_rng hj; simp only [WallMemory.lo, WallMemory.hi] at *; omega
theorem right_clean {k a b} (h : 6 ≤ a + b) : lapv k a b = WallMemory.lapv clean k a b := by
  have h2 := odd_e2 k; have h3 := e2_bnd (odd k)
  rw [lapv_big k a b (a.natAbs + 4 * k.natAbs + 100) (by omega),
    clean_big k a b (k / 2) (a.natAbs + 4 * k.natAbs + 100) (by omega) (by omega)]
  apply cat_congr; intro j _
  generalize hi : -((a.natAbs + 4 * k.natAbs + 100 : Nat) : Int) + (j : Int) = i
  rw [show -((a.natAbs + 4 * k.natAbs + 100 : Nat) : Int) + k / 2 + (j : Int) = i + k / 2 by omega]
  by_cases g : i < 0
  · rw [clean_vis, vis, vis0, wdV (by omega), px_le (by omega), py_le (by omega), sx_e2]
    congr 1 <;> omega
  · apply nil_eq <;> intro n
    · rcases (by omega : i = 0 ∨ 0 < i) with g | g
      · subst g; have := vis0_zero n; omega
      · have := vis0_pos g n; omega
    · have := clean_vis_bnd n; omega
theorem left_clean {k a b} (h : a + b ≤ -20) : lapv k a b = WallMemory.lapv clean k (a + 5) (b + 1) := by
  have h2 := odd_e2 k; have h3 := e2_bnd (odd k)
  rw [lapv_big k a b (a.natAbs + 4 * k.natAbs + 105) (by omega),
    clean_big k (a + 5) (b + 1) (k / 2 + e2 (odd k) / 2) (a.natAbs + 4 * k.natAbs + 105) (by omega) (by omega)]
  apply cat_congr; intro j _
  generalize hi : -((a.natAbs + 4 * k.natAbs + 105 : Nat) : Int) + (j : Int) = i
  rw [show -((a.natAbs + 4 * k.natAbs + 105 : Nat) : Int) + (k / 2 + e2 (odd k) / 2) + (j : Int)
    = i + k / 2 + e2 (odd k) / 2 by omega]
  by_cases g : 0 < i
  · rw [clean_vis, vis, vis0, wdV (by omega), px_gt (by omega), py_gt (by omega), sx_e2]
    congr 1 <;> omega
  · apply nil_eq <;> intro n
    · rcases (by omega : i = 0 ∨ i < 0) with g | g
      · subst g; have := vis0_zero n; omega
      · have := vis0_neg g n; omega
    · have := clean_vis_bnd n; omega

/-! ## Every square is met in the right colour -/
def chk (n v : Nat) : Bool := good false (cat (fun k => lapv k (-19 - (v : Int) + n) v) ((v : Int) / 2) 4)
theorem chk_ok : ∀ n < 25, ∀ v < 4, chk n v = true := by decide +kernel
theorem good4 (a b : Int) : good false (cat (fun k => lapv k a b) (b / 2) 4) = true := by
  by_cases h1 : 6 ≤ a + b
  · rw [cat_congr (g := fun k => WallMemory.lapv clean k a b) (lo' := b / 2) fun _ _ => right_clean h1]
    exact WallMemory.good_all clean a b 4
  · by_cases h2 : a + b ≤ -20
    · have e : cat (fun k => lapv k a b) (b / 2) 4 = cat (fun k => WallMemory.lapv clean k (a + 5) (b + 1)) (b / 2) 4 :=
        cat_congr fun j _ => left_clean (k := b / 2 + j) (a := a) (b := b) h2
      rw [e]
      by_cases hb : (b + 1) / 2 = b / 2
      · rw [← hb]; exact WallMemory.good_all clean (a + 5) (b + 1) 4
      · rw [cat_add _ _ 1 3, cat_nil (n := 1) fun j _ _ => Classical.byContradiction fun n => by
          have := WallMemory.lapv_rng n; omega]
        rw [show b / 2 + ((1 : Nat) : Int) = (b + 1) / 2 by omega]
        exact WallMemory.good_all clean (a + 5) (b + 1) 3
    · have h := chk_ok (a + b + 19).toNat (by omega) (b % 4).toNat (by omega)
      rw [chk] at h
      rw [← h]; congr 1; apply cat_congr; intro j _
      show lapv _ _ _ = lapv _ _ _
      rw [show b / 2 + (j : Int) = (((b % 4).toNat : Nat) : Int) / 2 + j + 2 * (b / 4) by omega, lapv_add]
      congr 1 <;> omega
theorem good_all (a b : Int) (n : Nat) : good false (cat (fun k => lapv k a b) (b / 2) n) = true := by
  have h := good4 a b
  by_cases hn : n ≤ 4
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm, cat_add, good_append, Bool.and_eq_true] at h; exact h.1
  · rw [cat_sub (lo' := b / 2) (n' := 4) (by omega) (by omega) (fun j hj => by have := lapv_rng hj; omega)]
    exact h
theorem wall_good (k a b) : good (wall k a b) (lapv k a b) = true := by
  by_cases hk : b / 2 ≤ k
  · have h := good_all a b ((k - b / 2).toNat + 1)
    rw [cat, good_append, Bool.and_eq_true, show b / 2 + ((k - b / 2).toNat : Int) = k by omega] at h
    exact h.2
  · rw [show lapv k a b = [] from Classical.byContradiction fun h => hk (lapv_rng h).1]; rfl
theorem wall_succ (k a b) : wall (k + 1) a b = par (wall k a b) (lapv k a b) := by
  by_cases hk : b / 2 ≤ k
  · rw [wall, show (k + 1 - b / 2).toNat = (k - b / 2).toNat + 1 by omega, cat, par_append,
      show b / 2 + ((k - b / 2).toNat : Int) = k by omega]; rfl
  · rw [show lapv k a b = [] from Classical.byContradiction fun h => hk (lapv_rng h).1,
      wall, wall, show (k + 1 - b / 2).toNat = 0 by omega, show (k - b / 2).toNat = 0 by omega]; rfl

/-! ## The ant at the start of block `i` on lap `k` -/
def part (k i a b : Int) : List Bool :=
  cat (fun j => vis k j a b) (lo (a + 4 * (k / 2))) (i - lo (a + 4 * (k / 2))).toNat
def S (k i : Int) : State :=
  { black := fun a b => par (wall k a b) (part k i a b),
    x := px (odd k) i - 4 * (k / 2), y := py (odd k) i + 4 * (k / 2), dx := 0, dy := 1 }
theorem part_succ (k i a b) : part k (i + 1) a b = part k i a b ++ vis k i a b := by
  by_cases h : lo (a + 4 * (k / 2)) ≤ i
  · rw [part, show (i + 1 - lo (a + 4 * (k / 2))).toNat = (i - lo (a + 4 * (k / 2))).toNat + 1 by omega, cat,
      show lo (a + 4 * (k / 2)) + ((i - lo (a + 4 * (k / 2))).toNat : Int) = i by omega]; rfl
  · rw [show vis k i a b = [] from Classical.byContradiction fun g => h (vis0_rng g).1,
      part, part, show (i + 1 - lo (a + 4 * (k / 2))).toNat = 0 by omega,
      show (i - lo (a + 4 * (k / 2))).toNat = 0 by omega]; rfl
theorem part_lo {k i a b} (h : i ≤ lo (a + 4 * (k / 2))) : part k i a b = [] := by
  rw [part, show (i - lo (a + 4 * (k / 2))).toNat = 0 by omega]; rfl
theorem part_hi {k i a b} (h : hi (a + 4 * (k / 2)) ≤ i) : part k i a b = lapv k a b := by
  have := lo_le (a + 4 * (k / 2))
  exact cat_sub (by omega) (by omega) (fun j hj => by have := vis0_rng hj; omega)
theorem S_vis (k i a b) : vl (evS (wd (odd k) i) (S k i)) a b = vis k i a b := by
  have h := ev_shift (wd (odd k) i) 0 0 0 1 (px (odd k) i - 4 * (k / 2)) (py (odd k) i + 4 * (k / 2))
  rw [Int.zero_add, Int.zero_add] at h
  have h' : evS (wd (odd k) i) (S k i) = _ := h
  rw [h', vl_shift, vis, vis0]; congr 1 <;> omega
theorem S_foll (k i) : foll (wd (odd k) i) (S k i) := by
  apply foll_of_good; intro a b
  rw [S_vis]
  have h := wall_good k a b
  generalize hu : hi (a + 4 * (k / 2)) = u at *
  have h1 : lapv k a b = part k (max (i + 1) u) a b := (part_hi (by omega)).symm
  have h2 : ∀ n : Nat, ∃ l, part k (i + 1 + n) a b = part k (i + 1) a b ++ l := by
    intro n; induction n with
    | zero => exact ⟨[], by simp⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨l ++ vis k (i + 1 + n) a b, by
        rw [show i + 1 + ((n + 1 : Nat) : Int) = i + 1 + n + 1 by omega, part_succ, hl, List.append_assoc]⟩
  obtain ⟨l, hl⟩ := h2 (max (i + 1) u - (i + 1)).toNat
  rw [show i + 1 + ((max (i + 1) u - (i + 1)).toNat : Int) = max (i + 1) u by omega] at hl
  rw [h1, hl, part_succ, good_append, good_append, Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1.2
theorem S_run (k i) : run (wd (odd k) i).length (S k i) = S k (i + 1) := by
  obtain ⟨h1, h2⟩ := good_of_foll _ _ (S_foll k i)
  have h := fin_shift (wd (odd k) i) 0 0 0 1 (px (odd k) i - 4 * (k / 2)) (py (odd k) i + 4 * (k / 2))
  rw [Int.zero_add, Int.zero_add, fin_wd] at h
  have h3 : finS (wd (odd k) i) (S k i) = _ := h
  rw [h3] at h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨hx, hy, hdx, hdy⟩ := h2
  have hb : (run (wd (odd k) i).length (S k i)).black = (S k (i + 1)).black := by
    funext a b
    rw [(h1 a b).2, S_vis]
    simp only [S]; rw [part_succ, par_append]
  generalize run (wd (odd k) i).length (S k i) = z at *
  cases z; simp only [S] at *; simp only [State.mk.injEq]
  exact ⟨hb, by omega, by omega, hdx, hdy⟩

/-! ## The two-sided orbit of a lap -/
def len (k i : Int) : Int := (wd (odd k) i).length
/-- time at which block `i` starts on lap `k`; the joint (block 0) starts at time 0 -/
def time (k i : Int) : Int := isum (len k) i
theorem len_eq (k i) : len k i = if i = 0 then ((Mj (odd k)).length : Int) else 32 := by
  by_cases h : i = 0
  · subst h; rfl
  · rw [len, wdV h, ite_eq_right h]; rfl
theorem Mj_len (e) : (Mj e).length = if e then 134 else 62 := by cases e <;> rfl
theorem len_pos (k) : ∀ i, 1 ≤ len k i := by
  intro i; rw [len_eq, Mj_len]; split <;> try split
  all_goals omega
noncomputable def blk (k s : Int) : Int := Classical.choose (locate (len_pos k) s)
theorem blk_spec (k s) : time k (blk k s) ≤ s ∧ s < time k (blk k s + 1) :=
  Classical.choose_spec (locate (len_pos k) s)
theorem blk_eq {k s i} (h1 : time k i ≤ s) (h2 : s < time k (i + 1)) : blk k s = i :=
  locate_unique (len_pos k) (blk_spec k s).1 (blk_spec k s).2 h1 h2
/-- state of the ant at time `s` of lap `k` -/
noncomputable def orbit (k s : Int) : State := run (s - time k (blk k s)).toNat (S k (blk k s))
theorem time_succ (k i) : time k (i + 1) = time k i + len k i := isum_succ _ _
theorem orbit_at (k i) (n : Nat) (h : (n : Int) < len k i) : orbit k (time k i + n) = run n (S k i) := by
  have := time_succ k i
  rw [orbit, blk_eq (i := i) (by omega) (by omega)]; congr 1; omega
theorem orbit_split (k s) : ∃ (i : Int) (n : Nat), s = time k i + n ∧ (n : Int) < len k i :=
  ⟨blk k s, (s - time k (blk k s)).toNat, by have := blk_spec k s; omega, by
    have := blk_spec k s; have := time_succ k (blk k s); omega⟩
theorem orbit_step (k s) : orbit k (s + 1) = step (orbit k s) := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split k s
  have h : step (orbit k (time k i + n)) = run (n + 1) (S k i) := by
    rw [orbit_at k i n hn, run_add]; rfl
  rw [h]
  by_cases h1 : ((n + 1 : Nat) : Int) < len k i
  · rw [show time k i + (n : Int) + 1 = time k i + ((n + 1 : Nat) : Int) by omega, orbit_at k i _ h1]
  · have h2 : n + 1 = (wd (odd k) i).length := by simp only [len] at hn h1; omega
    have h3 := time_succ k i
    have h4 : time k i + (n : Int) + 1 = time k (i + 1) + ((0 : Nat) : Int) := by omega
    rw [h4, orbit_at k (i + 1) 0 (by have := len_pos k (i + 1); omega), h2, S_run]; rfl
theorem orbit_turn (k i) (n : Nat) (h : n < (wd (odd k) i).length) :
    (orbit k (time k i + n)).black (orbit k (time k i + n)).x (orbit k (time k i + n)).y
      = (wd (odd k) i).getD n R := by
  rw [orbit_at k i n (by simp only [len]; omega)]; exact WallMemory.foll_get _ _ _ (S_foll k i) h
theorem orbit_black (k i a b) (n : Nat) (h : (n : Int) < len k i) (hv : vis k i a b = []) :
    (orbit k (time k i + n)).black a b = par (wall k a b) (part k i a b) := by
  rw [orbit_at k i n h, untouched _ _ _ a b (S_foll k i) (by simp only [len] at h; omega) (by rw [S_vis]; exact hv)]
  rfl
theorem time_mono (k) {i j : Int} (h : i ≤ j) : time k i + (j - i) ≤ time k j := isum_mono (len_pos k) h
theorem orbit_early (k a b s) (h : s < time k (lo (a + 4 * (k / 2)))) : (orbit k s).black a b = wall k a b := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split k s
  have hi : i < lo (a + 4 * (k / 2)) := Classical.byContradiction fun g => by
    have := time_mono k (show lo (a + 4 * (k / 2)) ≤ i by omega); omega
  rw [orbit_black k i a b n hn (Classical.byContradiction fun g => by have := vis0_rng g; omega),
    part_lo (by omega)]; rfl
theorem orbit_late (k a b s) (h : time k (hi (a + 4 * (k / 2))) ≤ s) : (orbit k s).black a b = wall (k + 1) a b := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split k s
  have hi' : hi (a + 4 * (k / 2)) ≤ i := Classical.byContradiction fun g => by
    have := time_mono k (show i + 1 ≤ hi (a + 4 * (k / 2)) by omega); have := time_succ k i; omega
  rw [orbit_black k i a b n hn (Classical.byContradiction fun g => by have := vis0_rng g; omega),
    part_hi (by omega), wall_succ]

/-! ## The word of a lap -/
/-- the turns `... V V V (joint) V V V ...`, the joint `M0` (`k` even) or `M1` (`k` odd) starting at time 0 -/
def lapTurn (k s : Int) : Bool :=
  if s < 0 then V.getD (s % 32).toNat R
  else if s < (Mj (odd k)).length then (Mj (odd k)).getD s.toNat R
  else V.getD ((s - (Mj (odd k)).length) % 32).toNat R
theorem time_neg (k) : ∀ n : Nat, time k (-(n : Int)) = -32 * n
  | 0 => rfl
  | n + 1 => by
    have h := time_succ k (-((n + 1 : Nat) : Int))
    rw [show -((n + 1 : Nat) : Int) + 1 = -(n : Int) by omega, time_neg k n, len_eq, ite_eq_right (by omega)] at h
    omega
theorem time_pos (k) : ∀ n : Nat, time k ((n : Int) + 1) = (Mj (odd k)).length + 32 * n
  | 0 => by
    have h := time_succ k 0
    rw [len_eq, ite_eq_left rfl, show time k 0 = 0 from rfl] at h
    simpa using h
  | n + 1 => by
    have h := time_succ k ((n : Int) + 1)
    rw [time_pos k n, len_eq, ite_eq_right (by omega)] at h
    rw [show ((n + 1 : Nat) : Int) + 1 = (n : Int) + 1 + 1 by omega, h]; omega
theorem lap_turns (k s) : (orbit k s).black (orbit k s).x (orbit k s).y = lapTurn k s := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split k s
  rw [orbit_turn k i n (by simp only [len] at hn; omega)]
  rw [len_eq] at hn
  rcases Int.lt_trichotomy i 0 with h | h | h
  · rw [ite_eq_right (by omega)] at hn
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    have ht := time_neg k m
    rw [show -(m : Int) = i by omega] at ht
    rw [lapTurn, ite_eq_left (by omega), show ((time k i + (n : Int)) % 32).toNat = n by omega, wdV (by omega)]
  · subst h
    rw [ite_eq_left rfl] at hn
    rw [show time k 0 = 0 from rfl, lapTurn, ite_eq_right (by omega), ite_eq_left (by omega),
      show (0 + (n : Int)).toNat = n by omega]; rfl
  · rw [ite_eq_right (by omega)] at hn
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - 1 by omega)
    have ht := time_pos k m
    rw [show (m : Int) + 1 = i by omega] at ht
    rw [lapTurn, ite_eq_right (by omega), ite_eq_right (by omega),
      show ((time k i + (n : Int) - (Mj (odd k)).length) % 32).toNat = n by omega, wdV (by omega)]

/-! ## Two laps move everything by `(-4, 4)` -/
theorem wall_add (k m a b) : wall (k + 2 * m) a b = wall k (a + 4 * m) (b - 4 * m) := by
  rw [wall, wall, show (k + 2 * m - b / 2).toNat = (k - (b - 4 * m) / 2).toNat by omega]
  congr 1; apply cat_congr; intro j _
  rw [← lapv_add]; congr 1; omega
/-- the whole picture moved by `(-4 m, 4 m)` -/
def mv (m : Int) (s : State) : State :=
  { black := fun a b => s.black (a + 4 * m) (b - 4 * m), x := s.x - 4 * m, y := s.y + 4 * m, dx := s.dx, dy := s.dy }
theorem mv_step (m s) : step (mv m s) = mv m (step s) := by
  have e1 : s.x - 4 * m + 4 * m = s.x := by omega
  have e2 : s.y + 4 * m - 4 * m = s.y := by omega
  simp only [step, mv, e1, e2, State.mk.injEq, and_true]
  refine ⟨?_, by omega, by omega⟩
  funext a b
  by_cases h : a = s.x - 4 * m ∧ b = s.y + 4 * m
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]
theorem mv_run (m) : ∀ n s, run n (mv m s) = mv m (run n s)
  | 0, _ => rfl
  | n + 1, s => by rw [run, mv_step, mv_run m n]; rfl
theorem S_add (k m i) : S (k + 2 * m) i = mv m (S k i) := by
  have e : (k + 2 * m) / 2 = k / 2 + m := by omega
  simp only [S, mv, part, wall_add, vis_add, odd_add, e, State.mk.injEq, and_true]
  refine ⟨?_, by omega, by omega⟩
  funext a b
  rw [show a + 4 * (k / 2 + m) = a + 4 * m + 4 * (k / 2) by omega]
theorem time_add (k m) : time (k + 2 * m) = time k := by
  have : len (k + 2 * m) = len k := by funext i; simp only [len, odd_add]
  funext i; rw [time, this]; rfl
theorem orbit_add (k m s) : orbit (k + 2 * m) s = mv m (orbit k s) := by
  obtain ⟨i, n, rfl, hn⟩ := orbit_split k s
  rw [orbit_at k i n hn, ← mv_run, ← S_add, ← time_add k m,
    orbit_at (k + 2 * m) i n (by rw [len, odd_add]; exact hn)]

/-! ## The clean walls on the two sides -/
theorem wall_right {k a b} (h : 6 ≤ a + b) : wall k a b = WallMemory.wall clean k a b := by
  rw [wall, WallMemory.wall]; congr 1
  exact cat_congr fun j _ => right_clean h
theorem wall_left {k a b} (h : a + b ≤ -20) : wall k a b = WallMemory.wall clean k (a + 5) (b + 1) := by
  rw [wall, WallMemory.wall]; congr 1
  have e : ∀ n, cat (fun k => lapv k a b) (b / 2) n = cat (fun k => WallMemory.lapv clean k (a + 5) (b + 1)) (b / 2) n :=
    fun n => cat_congr fun j _ => left_clean (k := b / 2 + j) (a := a) (b := b) h
  rw [e]
  by_cases hk : b / 2 ≤ k
  · by_cases hb : (b + 1) / 2 = b / 2
    · rw [hb]
    · by_cases hk' : k = b / 2
      · rw [show (k - b / 2).toNat = 0 by omega, show (k - (b + 1) / 2).toNat = 0 by omega]; rfl
      · rw [show (k - b / 2).toNat = 1 + (k - (b + 1) / 2).toNat by omega, cat_add,
          cat_nil (n := 1) fun j _ _ => Classical.byContradiction fun n => by have := WallMemory.lapv_rng n; omega,
          show b / 2 + ((1 : Nat) : Int) = (b + 1) / 2 by omega]; rfl
  · rw [show (k - b / 2).toNat = 0 by omega, show (k - (b + 1) / 2).toNat = 0 by omega]; rfl
theorem wall_white (k a b) (h : 2 * k - 1 ≤ b) : wall k a b = false := by
  rw [wall, cat_nil fun j h1 h2 => Classical.byContradiction fun n => by have := lapv_row n; omega]; rfl

/-! ## The joint has a place, and it moves -/
/-- the column of the joint before lap `k` -/
def jcol (k : Int) : Int := -2 * k - 2
theorem edge_chk : ∀ e : Bool, (∀ n : Nat, n < 20 → par false (lapv0 e (-e2 e - 5 - (n : Int)) (e2 e)) = false) ∧
    par false (lapv0 e (-e2 e - 4) (e2 e)) = true := by decide +kernel
theorem wall_top (k a) : wall k a (2 * k - 2) = par false (lapv0 (odd (k - 1)) (a + 4 * ((k - 1) / 2)) (e2 (odd (k - 1)))) := by
  have := odd_e2 (k - 1)
  rw [wall, show (k - (2 * k - 2) / 2).toNat = 1 by omega]
  simp only [cat, List.nil_append]
  rw [show (2 * k - 2) / 2 + ((0 : Nat) : Int) = k - 1 by omega, lapv]; congr 2; omega
/-- The row `2k - 2` is the outermost row of the wall in front of the joint.  Before lap `k` its
leftmost black square is in column `jcol k = -2k - 2`: here the wall steps down. -/
theorem joint_edge (k : Int) : wall k (jcol k) (2 * k - 2) = true ∧ ∀ a, a < jcol k → wall k a (2 * k - 2) = false := by
  have h1 := odd_e2 (k - 1); have h2 := e2_bnd (odd (k - 1))
  constructor
  · rw [wall_top, ← (edge_chk (odd (k - 1))).2]
    apply congrArg (par false); apply congrArg (lapv0 _ · _); simp only [jcol]; omega
  · intro a ha
    simp only [jcol] at ha
    rw [wall_top]
    by_cases h : -e2 (odd (k - 1)) - 25 < a + 4 * ((k - 1) / 2)
    · refine Eq.trans ?_ ((edge_chk (odd (k - 1))).1 (-e2 (odd (k - 1)) - 5 - (a + 4 * ((k - 1) / 2))).toNat (by omega))
      apply congrArg (par false); apply congrArg (lapv0 _ · _); omega
    · rw [lapv0, cat_nil fun j _ _ => Classical.byContradiction fun n => ?_]; · rfl
      rcases Int.lt_trichotomy j 0 with g | g | g
      · have := vis0_neg g n; omega
      · subst g; have := vis0_zero n; omega
      · have := vis0_pos g n; omega
/-- After `n > 0` double laps the wall is NOT the first one moved straight out by `(0, 4n)`, as it is for
every wall of fixed joints (`WallMemory.wall_two`): the joint has moved along the wall. -/
theorem really_moves (k : Int) (n : Nat) (hn : 0 < n) : ∃ a b, wall (k + 2 * n) a b ≠ wall k a (b - 4 * n) := by
  refine ⟨jcol (k + 2 * n), 2 * (k + 2 * n) - 2, ?_⟩
  rw [(joint_edge (k + 2 * n)).1, show 2 * (k + 2 * (n : Int)) - 2 - 4 * n = 2 * k - 2 by omega,
    (joint_edge k).2 _ (by simp only [jcol]; omega)]
  decide

/-! ## Finite pieces: a pass over blocks `i .. i + n - 1` on any board that agrees locally -/
theorem px_succ (e i) : px e (i + 1) ≤ px e i - 4 := by
  have := e2_bnd e
  rcases (by omega : i < 0 ∨ i = 0 ∨ 0 < i) with h | h | h
  · rw [px_le (by omega), px_le (by omega)]; omega
  · rw [px_gt (by omega), px_le (by omega)]; omega
  · rw [px_gt (by omega), px_gt (by omega)]; omega
theorem px_mono (e i) : ∀ n : Nat, px e (i + n) ≤ px e i
  | 0 => by simp
  | n + 1 => by
    have h1 := px_mono e i n; have h2 := px_succ e (i + n)
    rw [show i + ((n + 1 : Nat) : Int) = i + n + 1 by omega]; omega
theorem vis_box {k i a b} (h : vis k i a b ≠ []) :
    px (odd k) (i + 1) - 4 ≤ a + 4 * (k / 2) ∧ a + 4 * (k / 2) ≤ px (odd k) i + 1 ∧ 2 * k - 6 ≤ b ∧ b ≤ 2 * k := by
  have := e2_bnd (odd k); have := odd_e2 k
  rcases (by omega : i < 0 ∨ i = 0 ∨ 0 < i) with g | g | g
  · rw [px_le (by omega), px_le (by omega)]; have := vis0_neg g h; omega
  · subst g; rw [px_gt (by omega), px_le (by omega)]; have := vis0_zero h; omega
  · rw [px_gt (by omega), px_gt (by omega)]; have := vis0_pos g h; omega
/-- **Finite version.**  Let the ant stand at the start of block `i` on any board which agrees with the board of the
infinite wall in a finite box around the blocks `i .. i + n - 1` (rows `2k - 6 .. 2k`).  Then after the time of these
`n` blocks it stands at the start of block `i + n`; where the boards agreed they agree again, and outside the box
nothing has changed. -/
theorem finite_pass (k i : Int) (s : State) : ∀ n : Nat,
    (s.x = (S k i).x ∧ s.y = (S k i).y ∧ s.dx = 0 ∧ s.dy = 1) →
    (∀ a b, px (odd k) (i + n) - 4 ≤ a + 4 * (k / 2) → a + 4 * (k / 2) ≤ px (odd k) i + 1 →
      2 * k - 6 ≤ b → b ≤ 2 * k → s.black a b = (S k i).black a b) →
    let z := run (time k (i + n) - time k i).toNat s
    (z.x = (S k (i + n)).x ∧ z.y = (S k (i + n)).y ∧ z.dx = 0 ∧ z.dy = 1) ∧
    (∀ a b, s.black a b = (S k i).black a b → z.black a b = (S k (i + n)).black a b) ∧
    (∀ a b, ¬ (px (odd k) (i + n) - 4 ≤ a + 4 * (k / 2) ∧ a + 4 * (k / 2) ≤ px (odd k) i + 1 ∧
      2 * k - 6 ≤ b ∧ b ≤ 2 * k) → z.black a b = s.black a b)
  | 0, hp, hb => by
    rw [show i + ((0 : Nat) : Int) = i by omega, show (time k i - time k i).toNat = 0 by omega]
    exact ⟨hp, fun _ _ h => h, fun _ _ _ => rfl⟩
  | n + 1, hp, hb => by
    have x1 := px_succ (odd k) (i + n); have m1 := px_mono (odd k) i n
    have t1 := time_succ k (i + n); have t2 := time_mono k (show i ≤ i + n by omega)
    have ih := finite_pass k i s n hp (fun a b h1 h2 h3 h4 => hb a b (by
      rw [show i + ((n + 1 : Nat) : Int) = i + n + 1 by omega]; omega) h2 h3 h4)
    dsimp only at ih ⊢
    rw [show i + ((n + 1 : Nat) : Int) = i + n + 1 by omega] at hb ⊢
    rw [show (time k (i + n + 1) - time k i).toNat = (time k (i + n) - time k i).toNat
      + (wd (odd k) (i + n)).length by simp only [len] at t1; omega, run_add]
    generalize run (time k (i + n) - time k i).toNat s = z at ih ⊢
    obtain ⟨p1, p2, p3⟩ := ih
    have box : ∀ a b, vis k (i + n) a b ≠ [] → px (odd k) (i + n + 1) - 4 ≤ a + 4 * (k / 2) ∧
        a + 4 * (k / 2) ≤ px (odd k) i + 1 ∧ 2 * k - 6 ≤ b ∧ b ≤ 2 * k := by
      intro a b h; have := vis_box h; omega
    have ag := agree (wd (odd k) (i + n)) z (S k (i + n)) (S_foll k (i + n)) p1 (fun a b h => by
      rw [S_vis] at h
      obtain ⟨b1, b2, b3, b4⟩ := box a b h
      exact p2 a b (hb a b b1 b2 b3 b4))
    rw [S_run] at ag
    refine ⟨ag.1, fun a b h => (ag.2 a b).1 (p2 a b h), fun a b h => ?_⟩
    rw [(ag.2 a b).2 (by rw [S_vis]; exact Classical.byContradiction fun g => h (box a b g)),
      p3 a b (by omega)]

/-! ## Main theorem -/
/-- **A joint that moves for ever.**  In an infinite wall that runs in direction `-x` (outside `+y`), for every lap `k`:
1. `orbit k` is a complete two-sided trajectory of Langton's ant;
2. its turns are `... V V V M0 V V V ...` (`k` even) or `... V V V M1 V V V ...` (`k` odd), the joint starting at time 0;
3. block `i` (`0` is the joint) starts at an explicit place, facing north; from the joint on the wall is one row lower;
4. every square has at all early times the colour given by `wall k`,
5. and at all late times the colour given by `wall (k + 1)`, the board that the next lap finds;
6. rows from `2k - 1` on are white before lap `k`;
7. `n` double laps move the board by exactly `(-4n, 4n)`, and so the whole trajectory;
8. right of the diagonal strip `-20 < a + b < 6` the board is that of the clean wall `V^inf`, for every `k`;
9. left of the strip it is that of the same clean wall moved by `(-5, -1)`, for every `k`;
10. the joint is at column `jcol k = -2k - 2`: the leftmost black square of the outermost row `2k - 2`. -/
theorem moving_joint (k : Int) :
    (∀ s, orbit k (s + 1) = step (orbit k s)) ∧
    (∀ s, (orbit k s).black (orbit k s).x (orbit k s).y = lapTurn k s) ∧
    (∀ i, (orbit k (time k i)).x = px (odd k) i - 4 * (k / 2) ∧ (orbit k (time k i)).y = py (odd k) i + 4 * (k / 2) ∧
      (orbit k (time k i)).dx = 0 ∧ (orbit k (time k i)).dy = 1) ∧
    (∀ a b, ∃ T, ∀ s, s ≤ T → (orbit k s).black a b = wall k a b) ∧
    (∀ a b, ∃ T, ∀ s, T ≤ s → (orbit k s).black a b = wall (k + 1) a b) ∧
    (∀ a b, 2 * k - 1 ≤ b → wall k a b = false) ∧
    (∀ n, (∀ a b, wall (k + 2 * n) a b = wall k (a + 4 * n) (b - 4 * n)) ∧ ∀ s, orbit (k + 2 * n) s = mv n (orbit k s)) ∧
    (∀ a b, 6 ≤ a + b → wall k a b = WallMemory.wall clean k a b) ∧
    (∀ a b, a + b ≤ -20 → wall k a b = WallMemory.wall clean k (a + 5) (b + 1)) ∧
    (wall k (-2 * k - 2) (2 * k - 2) = true ∧ ∀ a, a < -2 * k - 2 → wall k a (2 * k - 2) = false) := by
  refine ⟨orbit_step k, lap_turns k, fun i => ?_, fun a b => ⟨time k (lo (a + 4 * (k / 2))) - 1, fun s hs =>
    orbit_early k a b s (by omega)⟩, fun a b => ⟨_, orbit_late k a b⟩, wall_white k,
    fun n => ⟨wall_add k n, orbit_add k n⟩, fun a b => wall_right, fun a b => wall_left, joint_edge k⟩
  have h := orbit_at k i 0 (by have := len_pos k i; omega)
  rw [show time k i + ((0 : Nat) : Int) = time k i by omega] at h
  rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩
end MovingJoint
