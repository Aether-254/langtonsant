import WallMemory
/-
Finite starts that store bits for ever.

Take the expanding 12-square spiral of `TwelveSquareSpiral` (P. Cai / offroad-ant).  One of its walls
is changed on a fixed set of columns: a finite block word with joints is put in place of clean `V`s.
Main result (`spiral_memory`): for every finite bit string there is a FINITE board from which the ant
never enters a highway of any period, and from which every bit stays readable for ever, at one square
per bit and lap, at times that depend only on the number of bits.
Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
namespace WallMemory
open Langton

/-! ## Two runs that differ only on a region `D` -/
theorem foll_append (u v) : ∀ s, foll (u ++ v) s ↔ foll u s ∧ foll v (run u.length s) := by
  induction u with
  | nil => intro s; simp [foll, run]
  | cons b u ih => intro s; simp only [List.cons_append, foll, ih, List.length_cons, run, and_assoc]
theorem vl_none {l : List Ev} {a b : Int} (h : ∀ e ∈ l, ¬ (e.1 = a ∧ e.2.1 = b)) : vl l a b = [] := by
  simp only [vl, List.filterMap_eq_nil_iff]
  intro e he; exact ite_eq_right (h e he)

/-- `z'` has the ant of `z`, the board of `z` outside `D`, and the board `g` in `D` -/
structure Rl (D : Int → Int → Prop) (g : Int → Int → Bool) (z z' : State) : Prop where
  px : z'.x = z.x
  py : z'.y = z.y
  pdx : z'.dx = z.dx
  pdy : z'.dy = z.dy
  off : ∀ a b, ¬ D a b → z'.black a b = z.black a b
  on : ∀ a b, D a b → z'.black a b = g a b
theorem Rl.go {D g g' z z' w w'} (h : Rl D g z z') (hw : foll w z)
    (h1 : ∀ a b, ¬ D a b → vl (evS w' z') a b = vl (evS w z) a b)
    (h2 : ∀ a b, D a b → good (g a b) (vl (evS w' z') a b) = true ∧ par (g a b) (vl (evS w' z') a b) = g' a b)
    (h3 : finS w' z' = finS w z) : foll w' z' ∧ Rl D g' (run w.length z) (run w'.length z') := by
  obtain ⟨z1, z2⟩ := good_of_foll w z hw
  have hs : foll w' z' := by
    apply foll_of_good; intro a b
    by_cases hd : D a b
    · rw [h.on a b hd]; exact (h2 a b hd).1
    · rw [h.off a b hd, h1 a b hd]; exact (z1 a b).1
  obtain ⟨s1, s2⟩ := good_of_foll w' z' hs
  rw [h3, ← z2] at s2
  simp only [Prod.mk.injEq] at s2
  obtain ⟨p1, p2, p3, p4⟩ := s2
  refine ⟨hs, p1, p2, p3, p4, fun a b hd => ?_, fun a b hd => ?_⟩
  · rw [(s1 a b).2, (z1 a b).2, h1 a b hd, h.off a b hd]
  · rw [(s1 a b).2, h.on a b hd, (h2 a b hd).2]
theorem Rl.same {D g z z' w} (h : Rl D g z z') (hw : foll w z)
    (ha : ∀ e ∈ evS w z, ¬ D e.1 e.2.1) : foll w z' ∧ Rl D g (run w.length z) (run w.length z') := by
  have he : evS w z' = evS w z := by rw [evS, evS, h.px, h.py, h.pdx, h.pdy]
  refine h.go hw (fun a b _ => by rw [he]) (fun a b hd => ?_) (by rw [finS, finS, h.px, h.py, h.pdx, h.pdy])
  rw [he, vl_none fun e h1 h2 => ha e h1 (by rw [h2.1, h2.2]; exact hd)]
  exact ⟨rfl, rfl⟩

theorem cat_sub' {f : Int → List Bool} {lo lo' : Int} {n n' : Nat} (h1 : lo ≤ lo') (h2 : lo' + n' ≤ lo + n)
    (h : ∀ j, lo ≤ j → j < lo + n → f j ≠ [] → lo' ≤ j ∧ j < lo' + n') : cat f lo n = cat f lo' n' := by
  have z : ∀ j, lo ≤ j → j < lo + n → ¬ (lo' ≤ j ∧ j < lo' + n') → f j = [] :=
    fun j g1 g2 hj => Classical.byContradiction fun k => hj (h j g1 g2 k)
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ lo' - lo by omega)
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (lo + n) - (lo' + n') by omega)
  rw [show n = p + (n' + q) by omega, cat_add, cat_add, show lo + p = lo' by omega,
    cat_nil (lo := lo) fun j _ _ => z j (by omega) (by omega) (by omega),
    cat_nil (lo := lo' + n') fun j _ _ => z j (by omega) (by omega) (by omega)]
  simp

/-! ## Block words -/
/-- blocks `0 .. n - 1` of `c` on a lap of parity `e` -/
def toks (e : Bool) (c : Int → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => toks e c n ++ word e (c n)
theorem toks_succ (e c n) : toks e c (n + 1) = toks e c n ++ word e (c n) := rfl
def clean (_ : Int) : Bool := false
theorem reps_succ : ∀ n, reps (n + 1) = reps n ++ V
  | 0 => rfl
  | n + 1 => by
    show V ++ reps (n + 1) = (V ++ reps n) ++ V
    rw [reps_succ n, List.append_assoc]
theorem reps_add (m : Nat) : ∀ n, reps (m + n) = reps m ++ reps n
  | 0 => by simp [reps]
  | n + 1 => by rw [← Nat.add_assoc, reps_succ, reps_add m n, reps_succ, List.append_assoc]
theorem toks_clean (e) : ∀ n, toks e clean n = reps n
  | 0 => rfl
  | n + 1 => by rw [toks, toks_clean e n, reps_succ]; rfl
theorem toks_ev (c : Int → Bool) (k x0 y0 : Int) : ∀ n : Nat,
    fin (toks (odd k) c n) (x0 + sx k) (y0 + 2 * k) 0 1 = (x0 + X c n + sx k, y0 + 2 * k, 0, 1) ∧
    ∀ a b, vl (ev (toks (odd k) c n) (x0 + sx k) (y0 + 2 * k) 0 1) a b
      = cat (fun j => vis c k j (a - x0) (b - y0)) 0 n
  | 0 => by
    refine ⟨?_, fun _ _ => rfl⟩
    have : X c ((0 : Nat) : Int) = 0 := rfl
    simp only [toks, fin, this, Int.add_zero]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := toks_ev c k x0 y0 n
    have e1 := ev_shift (word (odd k) (c n)) 0 0 0 1 (x0 + X c n + sx k) (y0 + 2 * k)
    have e2 := fin_shift (word (odd k) (c n)) 0 0 0 1 (x0 + X c n + sx k) (y0 + 2 * k)
    rw [Int.zero_add, Int.zero_add] at e1 e2
    have hx := X_succ c n
    constructor
    · rw [toks, fin_append, h1, e2, fin0]
      simp only [Prod.mk.injEq, and_true]
      rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega]; omega
    · intro a b
      rw [toks, ev_append, vl_append, h2, h1, cat, e1, vl_shift]
      congr 1
      rw [vis, v0, Int.zero_add]; congr 1 <;> omega

/-! ## The changed part of the wall -/
/-- `c` has its joints in `1 .. n - 2`, and its first `n` blocks are as long as `q` clean ones -/
structure Pat (c : Int → Bool) (n q : Nat) : Prop where
  n2 : 2 ≤ n
  sup : ∀ i, c i = true → 1 ≤ i ∧ i < (n : Int) - 1
  wd : X c n = -4 * (q : Int)
theorem X_clean (i : Int) : X clean i = -4 * i := by
  have h : ∀ n : Nat, X clean n = -4 * (n : Int) ∧ X clean (-(n : Int)) = 4 * n := by
    intro n; induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have h1 := X_succ clean n; have h2 := X_succ clean (-((n + 1 : Nat) : Int))
      rw [show -((n + 1 : Nat) : Int) + 1 = -(n : Int) by omega] at h2
      have w : ∀ i, wid (clean i) = 4 := fun _ => rfl
      rw [w] at h1 h2
      rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega] at *
      omega
  by_cases hi : 0 ≤ i
  · have := (h i.toNat).1; rw [show (i.toNat : Int) = i by omega] at this; exact this
  · have := (h (-i).toNat).2; rw [show -((-i).toNat : Int) = i by omega] at this; omega
/-- the changed columns, in wall coordinates -/
def Cols (q : Nat) (a : Int) : Prop := -4 * (q : Int) + 4 ≤ a ∧ a ≤ -1
theorem Pat.x1 {c n q} (h : Pat c n q) : X c 1 = -4 := by
  have h1 := X_succ c 0
  have : c 0 = false := by cases h0 : c 0 with
    | false => rfl
    | true => have := h.sup 0 h0; omega
  rw [this] at h1; exact h1
theorem Pat.xn {c n q} (h : Pat c n q) : X c ((n : Int) - 1) = -4 * (q : Int) + 4 ∧ c ((n : Int) - 1) = false := by
  have h1 := X_succ c ((n : Int) - 1)
  have h0 : c ((n : Int) - 1) = false := by cases h0 : c ((n : Int) - 1) with
    | false => rfl
    | true => have := h.sup _ h0; omega
  rw [show (n : Int) - 1 + 1 = n by omega, h.wd, h0] at h1
  have : wid false = 4 := rfl
  exact ⟨by omega, h0⟩
theorem Pat.q2 {c n q} (h : Pat c n q) : 2 ≤ q := by
  have h1 := h.x1; have h2 := h.xn.1; have := X_mono c (show 1 ≤ (n : Int) - 1 by have := h.n2; omega)
  have := h.n2; omega
theorem Pat.inside {c n q} (h : Pat c n q) {k a b} (ha : Cols q a) :
    cat (fun j => vis c k j a b) 0 n = lapv c k a b := by
  have hn := h.n2
  have x1 := h.x1; have xn := h.xn.1
  have key : ∀ j, vis c k j a b ≠ [] → 0 ≤ j ∧ j < 0 + (n : Int) := by
    intro j hj; have hb := vis_bnd hj
    constructor
    · apply Classical.byContradiction; intro g
      have := X_mono c (show j + 1 ≤ 0 by omega); have : X c 0 = 0 := rfl; have := ha.2; omega
    · apply Classical.byContradiction; intro g
      have := X_mono c (show (n : Int) ≤ j by omega); have := h.wd; have := ha.1; omega
  have s1 := cat_sub (f := fun j => vis c k j a b) (lo := lo a) (n := (hi a - lo a).toNat + n) (lo' := 0) (n' := n)
    (by simp only [lo]; omega) (by simp only [lo, hi]; omega) key
  have s2 := cat_sub (f := fun j => vis c k j a b) (lo := lo a) (n := (hi a - lo a).toNat + n) (lo' := lo a)
    (n' := (hi a - lo a).toNat) (by omega) (by omega) (fun j hj => by have := vis_rng hj; simp only [lo, hi] at *; omega)
  rw [← s1, s2]; rfl
/-- outside the changed columns the blocks of `c` make the same turns as clean blocks -/
theorem Pat.outside {c n q} (h : Pat c n q) {k a b} (ha : ¬ Cols q a) :
    cat (fun j => vis c k j a b) 0 n = cat (fun j => vis clean k j a b) 0 q := by
  have hn := h.n2; have hq := h.q2
  have x1 := h.x1; obtain ⟨xn, cn⟩ := h.xn
  by_cases hr : a ≤ -1
  · have hl : a < -4 * (q : Int) + 4 := Classical.byContradiction fun g => ha ⟨by omega, hr⟩
    rw [cat_sub' (lo' := (n : Int) - 1) (n' := 1) (by omega) (by omega), cat_sub' (f := fun j => vis clean k j a b)
      (lo' := (q : Int) - 1) (n' := 1) (by omega) (by omega)]
    · simp only [cat, List.nil_append]
      rw [show (n : Int) - 1 + ((0 : Nat) : Int) = n - 1 by omega, show (q : Int) - 1 + ((0 : Nat) : Int) = q - 1 by omega,
        vis, vis, xn, cn, X_clean, show -4 * ((q : Int) - 1) = -4 * (q : Int) + 4 by omega]; rfl
    · intro j _ _ hj; have hb := vis_bnd hj; rw [X_clean, X_clean] at hb; omega
    · intro j _ _ hj; have hb := vis_bnd hj
      refine ⟨Classical.byContradiction fun g => ?_, by omega⟩
      have := X_mono c (show j + 1 ≤ (n : Int) - 1 by omega); omega
  · rw [cat_sub' (lo' := 0) (n' := 1) (by omega) (by omega), cat_sub' (f := fun j => vis clean k j a b)
      (lo' := 0) (n' := 1) (by omega) (by omega)]
    · have c0 : c 0 = false := by cases h0 : c 0 with
        | false => rfl
        | true => have := h.sup 0 h0; omega
      simp only [cat, List.nil_append]
      rw [show (0 : Int) + ((0 : Nat) : Int) = 0 by omega, vis, vis, c0]; rfl
    · intro j _ _ hj; have hb := vis_bnd hj; rw [X_clean, X_clean] at hb; omega
    · intro j _ _ hj; have hb := vis_bnd hj
      refine ⟨by omega, Classical.byContradiction fun g => ?_⟩
      have := X_mono c (show 1 ≤ j by omega); omega

/-! ## Passing the changed blocks -/
/-- the changed region: columns `-4q - 1 .. -6`, rows from `r` on -/
def D (q : Nat) (r : Int) (a b : Int) : Prop := Cols q (a + 5) ∧ r ≤ b
theorem pass {c n q} (h : Pat c n q) {k r : Int} (hr : r ≤ 27 + 2 * k) {z z' : State}
    (hR : Rl (D q r) (fun a b => wall c k (a + 5) (b - 33)) z z')
    (hp : z.x = -5 + sx k ∧ z.y = 33 + 2 * k ∧ z.dx = 0 ∧ z.dy = 1) (hw : foll (reps q) z) :
    foll (toks (odd k) c n) z' ∧ Rl (D q r) (fun a b => wall c (k + 1) (a + 5) (b - 33))
      (run (reps q).length z) (run (toks (odd k) c n).length z') := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨c1, c2⟩ := toks_ev c k (-5) 33 n
  obtain ⟨d1, d2⟩ := toks_ev clean k (-5) 33 q
  rw [toks_clean] at d1 d2
  have e1 : evS (toks (odd k) c n) z' = ev (toks (odd k) c n) (-5 + sx k) (33 + 2 * k) 0 1 := by
    rw [evS, hR.px, hR.py, hR.pdx, hR.pdy, p1, p2, p3, p4]
  have e2 : evS (reps q) z = ev (reps q) (-5 + sx k) (33 + 2 * k) 0 1 := by rw [evS, p1, p2, p3, p4]
  have f1 : finS (toks (odd k) c n) z' = fin (toks (odd k) c n) (-5 + sx k) (33 + 2 * k) 0 1 := by
    rw [finS, hR.px, hR.py, hR.pdx, hR.pdy, p1, p2, p3, p4]
  have f2 : finS (reps q) z = fin (reps q) (-5 + sx k) (33 + 2 * k) 0 1 := by rw [finS, p1, p2, p3, p4]
  refine hR.go hw (fun a b hd => ?_) (fun a b hd => ?_) ?_
  · rw [e1, e2, c2, d2]
    by_cases ha : Cols q (a + 5)
    · have hb : b < r := Classical.byContradiction fun g => hd ⟨ha, by omega⟩
      rw [cat_nil fun j _ _ => Classical.byContradiction fun g => by have := vis_bnd g; omega,
        cat_nil fun j _ _ => Classical.byContradiction fun g => by have := vis_bnd g; omega]
    · rw [show a - -5 = a + 5 by omega]; exact h.outside ha
  · rw [e1, c2, show a - -5 = a + 5 by omega, h.inside hd.1]
    exact ⟨wall_good _ _ _ _, (wall_succ _ _ _ _).symm⟩
  · rw [f1, f2, c1, d1, h.wd, X_clean]

/-! ## The rest of a lap of the spiral avoids the changed region -/
/-- the word `w`, started at `(x, y)` with heading `(dx, dy)`, avoids `D` and ends as stated -/
structure Av (E : Int → Int → Prop) (w : List Bool) (x y dx dy x' y' dx' dy' : Int) : Prop where
  end_ : fin w x y dx dy = (x', y', dx', dy')
  av : ∀ e ∈ ev w x y dx dy, ¬ E e.1 e.2.1
theorem Av.app {E u v x y dx dy x' y' dx' dy' x'' y'' dx'' dy''} (h : Av E u x y dx dy x' y' dx' dy')
    (g : Av E v x' y' dx' dy' x'' y'' dx'' dy'') : Av E (u ++ v) x y dx dy x'' y'' dx'' dy'' := by
  refine ⟨by rw [fin_append, h.end_]; exact g.end_, fun e he => ?_⟩
  rw [ev_append, h.end_] at he
  rcases List.mem_append.1 he with he | he
  · exact h.av e he
  · exact g.av e he
/-- clean blocks running in direction `-x` -/
theorem av_reps {E : Int → Int → Prop} (n : Nat) (x y : Int)
    (h : ∀ a b, x - 4 * n ≤ a → a ≤ x + 1 → ¬ E a b) : Av E (reps n) x y 0 1 (x - 4 * n) y 0 1 := by
  obtain ⟨h1, h2⟩ := reps_ev (-4) 0 0 1 (fun x y => by
    have := fin_shift V 0 0 0 1 x y
    rw [Int.zero_add, Int.zero_add] at this
    rw [this, show fin V 0 0 0 1 = (-4, 0, 0, 1) from by decide +kernel]
    simp only [Prod.mk.injEq, and_true]; omega) n x y
  refine ⟨by rw [h2]; simp only [Prod.mk.injEq, and_true]; omega, fun e he => ?_⟩
  rw [h1] at he
  obtain ⟨j, hj, h3⟩ := List.mem_flatMap.1 he
  obtain ⟨e', h4, rfl⟩ := List.mem_map.1 h3
  have hj := List.mem_range.1 hj
  have h5 := ev_shift V 0 0 0 1 x y
  rw [Int.zero_add, Int.zero_add] at h5
  rw [h5] at h4
  obtain ⟨e'', h6, rfl⟩ := List.mem_map.1 h4
  have := bnd false false e'' h6
  have hw : wid false = 4 := rfl
  apply h <;> simp only [sh] <;> omega

/-- simple reasons why a segment of the spiral stays away from the region, on every lap -/
def awayV (g : Seg) (e : Ev) : Bool :=
  decide ((g.sx = 4 ∧ g.ux = 0 ∧ -5 ≤ e.1) ∨ (g.sx = 4 ∧ g.ux = -4 ∧ -5 ≤ e.1 - 4 * g.a) ∨
    (g.sy = 0 ∧ g.uy = -4 ∧ e.2.1 < 27) ∨ (g.sy = -4 ∧ g.uy = 0 ∧ e.2.1 < 27) ∨
    (g.sx = -4 ∧ g.ux = 0 ∧ e.1 ≤ -2))
def awayW (g : Seg) (e : Ev) : Bool :=
  decide ((g.sx + g.ux = 0 ∧ -5 ≤ e.1) ∨ (g.sx + g.ux = 4 ∧ -5 ≤ e.1) ∨
    (g.sy + g.uy = -4 ∧ e.2.1 < 27) ∨ (g.sx + g.ux = -4 ∧ e.1 ≤ -2))
def away (g : Seg) : Bool := g.evV.all (awayV g) && g.evW.all (awayW g)
theorem away_ok {g : Seg} (h : away g = true) {m q : Nat} (hq : q ≤ m) {r : Int} (hr : 27 ≤ r) :
    ∀ e ∈ segE m g, ¬ D q r e.1 e.2.1 := by
  simp only [away, Bool.and_eq_true, List.all_eq_true] at h
  intro e he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨j, hj, h3⟩ := List.mem_flatMap.1 he
    obtain ⟨e', h4, rfl⟩ := List.mem_map.1 h3
    have hj := List.mem_range.1 hj
    have := h.1 e' h4
    simp only [awayV, decide_eq_true_eq] at this
    simp only [D, Cols, sh]
    rcases this with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2] <;> omega
  · obtain ⟨e', h4, rfl⟩ := List.mem_map.1 he
    have := h.2 e' h4
    simp only [awayW, decide_eq_true_eq] at this
    simp only [D, Cols, sh]
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
theorem av_segs {l : List Seg} (hl : l.all away = true) {m q : Nat} (hq : q ≤ m) {r : Int} (hr : 27 ≤ r)
    {x y hx hy sx sy X Y HX HY SX SY : Int} (h : chain l x y hx hy sx sy (X, Y, HX, HY, SX, SY) = true) :
    Av (D q r) (l.flatMap (segW m)) (x + m * sx) (y + m * sy) hx hy (X + m * SX) (Y + m * SY) HX HY := by
  obtain ⟨h1, h2⟩ := chain_spec m X Y HX HY SX SY l x y hx hy sx sy h
  refine ⟨h2, fun e he => ?_⟩
  rw [h1] at he
  obtain ⟨g, hg, h3⟩ := List.mem_flatMap.1 he
  exact away_ok (List.all_eq_true.1 hl g hg) hq hr e h3

/-- the corner words `w72`, `w79` that follow the changed wall -/
def g2 : Seg := ⟨8, w72, 3, 33, 0, 1, 0, 4⟩
def g10 : Seg := ⟨7, w79, 1, 35, 0, 1, 0, 4⟩
def lA : List Seg := [⟨6, w70, 33, 4, 1, 0, 4, 0⟩, ⟨4, w1, 25, 33, 0, 1, 4, 4⟩]
def lB : List Seg :=
  [⟨6, w123, -34, 25, -1, 0, -4, 4⟩,
   ⟨3, w5, -34, -3, -1, 0, -4, 0⟩,
   ⟨6, w3, -25, -33, 0, -1, -4, -4⟩,
   ⟨4, w10, 5, -33, 0, -1, 0, -4⟩,
   ⟨6, w3, 35, -24, 1, 0, 4, -4⟩,
   ⟨5, w77, 35, 6, 1, 0, 4, 0⟩,
   ⟨5, w3, 27, 35, 0, 1, 4, 4⟩]
def lC : List Seg :=
  [⟨6, w130, -36, 27, -1, 0, -4, 4⟩,
   ⟨5, w10, -36, -1, -1, 0, -4, 0⟩,
   ⟨6, w1, -27, -35, 0, -1, -4, -4⟩,
   ⟨4, w5, 3, -35, 0, -1, 0, -4⟩,
   ⟨6, w1, 37, -26, 1, 0, 4, -4⟩]
theorem segs_eq : segs = lA ++ (g2 :: (lB ++ (g10 :: lC))) := rfl
theorem av_corner {g : Seg} (h : g.evW.all (awayW g) = true) {m q : Nat} (hq : q ≤ m) {r : Int} (_ : 27 ≤ r)
    (hd : g.hx = 0 ∧ g.hy = 1) (hs : g.sx = 0 ∧ g.sy = 4) {X Y HX HY : Int}
    (hf : fin g.w (g.px - 4 * g.a) g.py 0 1 = (X, Y, HX, HY)) :
    Av (D q r) g.w (g.px - 4 * g.a - 4 * m) (g.py + 4 * m) 0 1 (X - 4 * m) (Y + 4 * m) HX HY := by
  have e1 := ev_shift g.w (g.px - 4 * g.a) g.py 0 1 (-4 * m) (4 * m)
  have e2 := fin_shift g.w (g.px - 4 * g.a) g.py 0 1 (-4 * m) (4 * m)
  rw [show g.px - 4 * (g.a : Int) + -4 * m = g.px - 4 * g.a - 4 * m by omega] at e1 e2
  refine ⟨by rw [e2, hf]; simp only [Prod.mk.injEq, and_true]; omega, fun e he => ?_⟩
  rw [e1] at he
  obtain ⟨e', h4, rfl⟩ := List.mem_map.1 he
  have h5 : e' ∈ g.evW := by
    rw [Seg.evW, Seg.ux, Seg.uy, hd.1, hd.2, show g.px + (g.a : Int) * (-4 * 1) = g.px - 4 * g.a by omega,
      show g.py + (g.a : Int) * (4 * 0) = g.py by omega]; exact h4
  have := List.all_eq_true.1 h e' h5
  simp only [awayW, decide_eq_true_eq, Seg.ux, Seg.uy, hd.1, hd.2, hs.1, hs.2] at this
  simp only [D, Cols, sh]; omega

/-! ## One lap: the original word and the changed word -/
def pre (m : Nat) : List Bool := lA.flatMap (segW m) ++ reps 2
def mid (m q : Nat) : List Bool := reps (6 + m - q) ++ (w72 ++ (lB.flatMap (segW m) ++ reps 1))
def post (m q : Nat) : List Bool := reps (6 + m - q) ++ (w79 ++ lC.flatMap (segW m))
/-- **the turns of the changed spiral on double lap `m`**: as in the original spiral, but with `n` blocks
of `c` in place of `q` clean blocks in one wall, which is passed twice in each double lap -/
def lapC (c : Int → Bool) (n q m : Nat) : List Bool :=
  pre m ++ (toks false c n ++ (mid m q ++ (toks true c n ++ post m q)))
theorem lapW_split {m q : Nat} (h : q ≤ m) :
    lapW m = pre m ++ (reps q ++ (mid m q ++ (reps q ++ post m q))) := by
  have e2 : reps (g2.a + m) = reps 2 ++ (reps q ++ reps (6 + m - q)) := by
    rw [← reps_add, ← reps_add]; congr 1; simp only [g2]; omega
  have e3 : reps (g10.a + m) = reps 1 ++ (reps q ++ reps (6 + m - q)) := by
    rw [← reps_add, ← reps_add]; congr 1; simp only [g10]; omega
  have w2 : g2.w = w72 := rfl
  have w3 : g10.w = w79 := rfl
  rw [lapW, segs_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_append, List.flatMap_cons,
    segW, segW, e2, e3, w2, w3, pre, mid, post]
  simp only [List.append_assoc]

section
variable {m q : Nat} (hq : q ≤ m) {r : Int} (hr : 27 ≤ r)
include hq hr
theorem av_pre : Av (D q r) (pre m) (33 + 4 * m) 4 1 0 (-5) (33 + 4 * m) 0 1 := by
  have h1 := av_segs (l := lA) (by decide +kernel) hq hr
    (x := 33) (y := 4) (hx := 1) (hy := 0) (sx := 4) (sy := 0) (X := 3) (Y := 33) (HX := 0) (HY := 1) (SX := 0) (SY := 4)
    (by decide +kernel)
  have h2 := av_reps (E := D q r) 2 3 (33 + 4 * m) (fun a b h1 h2 => by simp only [D, Cols]; omega)
  rw [show (33 : Int) + m * 4 = 33 + 4 * m by omega, show (4 : Int) + m * 0 = 4 by omega,
    show (3 : Int) + m * 0 = 3 by omega] at h1
  exact h1.app h2
theorem av_mid : Av (D q r) (mid m q) (-5 - 4 * q) (33 + 4 * m) 0 1 (-3) (35 + 4 * m) 0 1 := by
  have h1 := av_reps (E := D q r) (6 + m - q) (-5 - 4 * q) (33 + 4 * m) (fun a b h1 h2 => by simp only [D, Cols]; omega)
  have h2 := av_corner (g := g2) (by decide +kernel) hq hr ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (X := -34) (Y := 25) (HX := -1) (HY := 0) (by decide +kernel)
  have h3 := av_segs (l := lB) (by decide +kernel) hq hr
    (x := -34) (y := 25) (hx := -1) (hy := 0) (sx := -4) (sy := 4) (X := 1) (Y := 35) (HX := 0) (HY := 1) (SX := 0) (SY := 4)
    (by decide +kernel)
  have h4 := av_reps (E := D q r) 1 1 (35 + 4 * m) (fun a b h1 h2 => by simp only [D, Cols]; omega)
  rw [show (-5 : Int) - 4 * q - 4 * ((6 + m - q : Nat) : Int) = -29 - 4 * m by omega] at h1
  have h2' : Av (D q r) w72 (-29 - 4 * m) (33 + 4 * m) 0 1 (-34 - 4 * m) (25 + 4 * m) (-1) 0 := h2
  rw [show (-34 : Int) + m * -4 = -34 - 4 * m by omega, show (25 : Int) + m * 4 = 25 + 4 * m by omega,
    show (1 : Int) + m * 0 = 1 by omega, show (35 : Int) + m * 4 = 35 + 4 * m by omega] at h3
  exact h1.app (h2'.app (h3.app h4))
theorem av_post : Av (D q r) (post m q) (-3 - 4 * q) (35 + 4 * m) 0 1 (37 + 4 * m) 4 1 0 := by
  have h1 := av_reps (E := D q r) (6 + m - q) (-3 - 4 * q) (35 + 4 * m) (fun a b h1 h2 => by simp only [D, Cols]; omega)
  have h2 := av_corner (g := g10) (by decide +kernel) hq hr ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (X := -36) (Y := 27) (HX := -1) (HY := 0) (by decide +kernel)
  have h3 := av_segs (l := lC) (by decide +kernel) hq hr
    (x := -36) (y := 27) (hx := -1) (hy := 0) (sx := -4) (sy := 4) (X := 37) (Y := 4) (HX := 1) (HY := 0) (SX := 4) (SY := 0)
    (by decide +kernel)
  rw [show (-3 : Int) - 4 * q - 4 * ((6 + m - q : Nat) : Int) = -27 - 4 * m by omega] at h1
  have h2' : Av (D q r) w79 (-27 - 4 * m) (35 + 4 * m) 0 1 (-36 - 4 * m) (27 + 4 * m) (-1) 0 := h2
  rw [show (-36 : Int) + m * -4 = -36 - 4 * m by omega, show (27 : Int) + m * 4 = 27 + 4 * m by omega,
    show (37 : Int) + m * 4 = 37 + 4 * m by omega, show (4 : Int) + m * 0 = 4 by omega] at h3
  exact h1.app (h2'.app h3)
end

/-- a word that avoids `D` keeps the relation, and we know where it ends -/
theorem Rl.av {E g z z' w x y dx dy x' y' dx' dy'} (h : Rl E g z z') (hw : foll w z)
    (hp : z.x = x ∧ z.y = y ∧ z.dx = dx ∧ z.dy = dy) (ha : Av E w x y dx dy x' y' dx' dy') :
    foll w z' ∧ Rl E g (run w.length z) (run w.length z') ∧
      ((run w.length z).x = x' ∧ (run w.length z).y = y' ∧ (run w.length z).dx = dx' ∧ (run w.length z).dy = dy') := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  have he : evS w z = ev w x y dx dy := by rw [evS, p1, p2, p3, p4]
  have hf : finS w z = fin w x y dx dy := by rw [finS, p1, p2, p3, p4]
  obtain ⟨h1, h2⟩ := h.same hw (by rw [he]; exact ha.av)
  have h3 := (good_of_foll w z hw).2
  rw [hf, ha.end_] at h3
  simp only [Prod.mk.injEq] at h3
  exact ⟨h1, h2, h3⟩
theorem reps_end (n : Nat) {z : State} (hw : foll (reps n) z) {x y : Int} (hp : z.x = x ∧ z.y = y ∧ z.dx = 0 ∧ z.dy = 1) :
    (run (reps n).length z).x = x - 4 * n ∧ (run (reps n).length z).y = y ∧
      (run (reps n).length z).dx = 0 ∧ (run (reps n).length z).dy = 1 := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  have h3 := (good_of_foll _ z hw).2
  have hf : finS (reps n) z = fin (reps n) x y 0 1 := by rw [finS, p1, p2, p3, p4]
  rw [hf, (av_reps (E := fun _ _ => False) n x y (fun _ _ _ _ h => h)).end_] at h3
  simpa only [Prod.mk.injEq] using h3

/-- the board of the wall `c` before lap `k`, at its place in the spiral -/
def wallAt (c : Int → Bool) (m : Nat) (a b : Int) : Bool := wall c (2 * m) (a + 5) (b - 33)
theorem lap_step {c n q} (h : Pat c n q) {m : Nat} (hq : q ≤ m) {r : Int} (hr : 27 ≤ r) (hr' : r ≤ 27 + 4 * m)
    {z' : State} (hR : Rl (D q r) (wallAt c m) (Z m) z') :
    foll (lapC c n q m) z' ∧ Rl (D q r) (wallAt c (m + 1)) (Z (m + 1)) (run (lapC c n q m).length z') := by
  have hf := (inv m).fol
  obtain ⟨q1, q2, q3, q4⟩ := (inv m).pos
  rw [lapW_split hq, foll_append, foll_append, foll_append, foll_append] at hf
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  have o0 : odd (2 * (m : Int)) = false := by unfold odd; apply decide_eq_false; omega
  have o1 : odd (2 * (m : Int) + 1) = true := by unfold odd; apply decide_eq_true; omega
  have s0 : sx (2 * (m : Int)) = 0 := by rw [sx, o0]; rfl
  have s1 : sx (2 * (m : Int) + 1) = 2 := by rw [sx, o1]; rfl
  obtain ⟨a1, r1, p1⟩ := hR.av f1 ⟨by rw [q1]; omega, by rw [q2]; omega, q3, q4⟩ (av_pre hq hr)
  obtain ⟨a2, r2⟩ := pass h (k := 2 * m) (by omega) r1 ⟨by rw [p1.1, s0]; omega, by rw [p1.2.1]; omega, p1.2.2⟩ f2
  have p2 := reps_end q f2 p1
  rw [o0] at a2 r2
  obtain ⟨a3, r3, p3⟩ := r2.av f3 p2 (av_mid hq hr)
  obtain ⟨a4, r4⟩ := pass h (k := 2 * m + 1) (by omega) r3
    ⟨by rw [p3.1, s1]; omega, by rw [p3.2.1]; omega, p3.2.2⟩ f4
  have p4 := reps_end q f4 p3
  rw [o1] at a4 r4
  obtain ⟨a5, r5, p5⟩ := r4.av f5 p4 (av_post hq hr)
  constructor
  · rw [lapC, foll_append, foll_append, foll_append, foll_append]; exact ⟨a1, a2, a3, a4, a5⟩
  · rw [Z_succ, lapW_split hq, lapC]
    simp only [List.length_append, run_add]
    have e : wallAt c (m + 1) = fun a b => wall c (2 * (m : Int) + 1 + 1) (a + 5) (b - 33) := by
      funext a b; rw [wallAt]; congr 1
    rw [e]; exact r5

/-! ## The changed start, and all its laps -/
def FinB (s : State) : Prop := ∃ l : List (Int × Int), ∀ a b, s.black a b = l.contains (a, b)
theorem FinB.step {s} (h : FinB s) : FinB (step s) := by
  obtain ⟨l, hl⟩ := h
  refine ⟨((s.x, s.y) :: l).filter fun p => (Langton.step s).black p.1 p.2, fun a b => ?_⟩
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, List.mem_cons]
  constructor
  · intro h
    refine ⟨?_, h⟩
    rw [step_black] at h
    by_cases hz : s.x = a ∧ s.y = b
    · left; rw [hz.1, hz.2]
    · rw [ite_eq_right hz, hl] at h; right; exact List.contains_iff_mem.1 h
  · exact fun h => h.2
theorem FinB.run {s} (h : FinB s) : ∀ n, FinB (run n s) := by
  intro n; induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih h.step

/-- the original spiral at double lap `q`, with six rows of one wall replaced by the wall of `c` -/
def start' (c : Int → Bool) (q : Nat) : State :=
  { Z q with black := fun a b =>
      if (-4 * (q : Int) + 4 ≤ a + 5 ∧ a + 5 ≤ -1) ∧ 27 + 4 * (q : Int) ≤ b then wallAt c q a b else (Z q).black a b }
theorem start_rl (c q) : Rl (D q (27 + 4 * q)) (wallAt c q) (Z q) (start' c q) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ h => ite_eq_right h, fun _ _ h => ite_eq_left h⟩
theorem start_fin (c q) : FinB (start' c q) := by
  obtain ⟨l, hl⟩ := FinB.run (s := start) ⟨cells, fun _ _ => rfl⟩ (tm q)
  refine ⟨(l ++ (List.range (4 * q)).flatMap fun i : Nat => (List.range 6).map fun j : Nat =>
    (-4 * (q : Int) - 1 + (i : Int), 27 + 4 * (q : Int) + (j : Int))).filter
      fun p => (start' c q).black p.1 p.2, fun a b => ?_⟩
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, List.mem_append]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  by_cases hd : D q (27 + 4 * q) a b
  · right
    rw [(start_rl c q).on a b hd] at h
    have hb : b < 33 + 4 * q := Classical.byContradiction fun g => by
      rw [wallAt, wall_white _ _ _ _ (by omega)] at h; cases h
    obtain ⟨⟨d1, d2⟩, d3⟩ := hd
    refine List.mem_flatMap.2 ⟨(a + 4 * q + 1).toNat, List.mem_range.2 (by omega),
      List.mem_map.2 ⟨(b - 27 - 4 * q).toNat, List.mem_range.2 (by omega), ?_⟩⟩
    simp only [Prod.mk.injEq]; omega
  · left
    rw [(start_rl c q).off a b hd] at h
    exact List.contains_iff_mem.1 ((hl a b).symm.trans h)

/-- time at which changed lap `j` starts -/
def tc (c : Int → Bool) (n q : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => tc c n q j + (lapC c n q (q + j)).length
theorem laps {c n q} (h : Pat c n q) : ∀ j,
    Rl (D q (27 + 4 * q)) (wallAt c (q + j)) (Z (q + j)) (run (tc c n q j) (start' c q)) ∧
    foll (lapC c n q (q + j)) (run (tc c n q j) (start' c q))
  | 0 => ⟨start_rl c q, (lap_step h (Nat.le_refl q) (by omega) (by omega) (start_rl c q)).1⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := laps h j
    have h3 := (lap_step h (by omega) (by omega) (by omega) h1).2
    rw [← run_add] at h3
    exact ⟨h3, (lap_step h (m := q + (j + 1)) (by omega) (by omega) (by omega) h3).1⟩
theorem lap_turn {c n q} (h : Pat c n q) (j i : Nat) (hi : i < (lapC c n q (q + j)).length) :
    (run (tc c n q j + i) (start' c q)).black (run (tc c n q j + i) (start' c q)).x (run (tc c n q j + i) (start' c q)).y
      = (lapC c n q (q + j))[i] := by
  rw [run_add]; exact Langton.foll_get _ _ (laps h j).2 i hi

/-! ## No highway -/
/-- a sequence that contains `V^M w70` with `M` as large as we like is not eventually periodic -/
theorem not_periodic (τ : Nat → Bool) (P : Nat) (hP : 0 < P)
    (h0 : ∀ N, ∃ (T M : Nat) (rest : List Bool), N ≤ T ∧ N ≤ M ∧
      ∀ i (hi : i < (reps M ++ (w70 ++ rest)).length), τ (T + i) = (reps M ++ (w70 ++ rest))[i]) :
    ¬ ∃ N, ∀ t, N ≤ t → τ (t + P) = τ t := by
  rintro ⟨N, h⟩
  have h32 : ∀ q t, N ≤ t → τ (t + q * P) = τ t := by
    intro q
    induction q with
    | zero => intro t _; simp
    | succ q ih => intro t ht; rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih t ht]
  obtain ⟨T, M, rest, hT, hM, hw⟩ := h0 (N + P)
  have hlen : (reps M ++ (w70 ++ rest)).length = 32 * M + (w70.length + rest.length) := by
    rw [List.length_append, reps_length, List.length_append]
  have hw0 : 32 < w70.length := by decide +kernel
  have h1 := hw (32 * (M - P) + 6) (by omega)
  have h2 := hw (32 * M + 6) (by omega)
  have e1 : (reps M ++ (w70 ++ rest))[32 * (M - P) + 6]? = V[6]? := reps_get _ _ _ _ (by omega) (by decide)
  have e2 : (reps M ++ (w70 ++ rest))[32 * M + 6]? = w70[6]? := by
    rw [List.getElem?_append_right (by rw [reps_length]; omega), reps_length,
      show 32 * M + 6 - 32 * M = 6 by omega, List.getElem?_append_left (by decide +kernel)]
  have h3 := h32 32 (T + (32 * (M - P) + 6)) (by omega)
  rw [show T + (32 * (M - P) + 6) + 32 * P = T + (32 * M + 6) by omega, h1, h2] at h3
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e1
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at e2
  rw [h3] at e2
  have : V[6]? = w70[6]? := e1.symm.trans e2
  exact absurd this (by decide +kernel)
theorem lapC_head (c n q m) : ∃ rest, lapC c n q m = reps (6 + m) ++ (w70 ++ rest) := by
  refine ⟨(reps (4 + m) ++ w1) ++ (reps 2 ++ (toks false c n ++ (mid m q ++ (toks true c n ++ post m q)))), ?_⟩
  simp only [lapC, pre, lA, List.flatMap_cons, List.flatMap_nil, segW, List.append_assoc, List.nil_append]
theorem lapC_pos (c n q m) : 0 < (lapC c n q m).length := by
  obtain ⟨rest, h⟩ := lapC_head c n q m
  rw [h, List.length_append, reps_length]; omega
theorem tc_ge (c n q) : ∀ j, j ≤ tc c n q j
  | 0 => Nat.zero_le _
  | j + 1 => by have := tc_ge c n q j; have := lapC_pos c n q (q + j); rw [tc]; omega
theorem changed_not_periodic {c n q} (h : Pat c n q) (P : Nat) (hP : 0 < P) :
    ¬ ∃ N, ∀ t, N ≤ t → (run (t + P) (start' c q)).black (run (t + P) (start' c q)).x (run (t + P) (start' c q)).y
      = (run t (start' c q)).black (run t (start' c q)).x (run t (start' c q)).y := by
  apply not_periodic (fun t => (run t (start' c q)).black (run t (start' c q)).x (run t (start' c q)).y) P hP
  intro N
  obtain ⟨rest, hr⟩ := lapC_head c n q (q + N)
  refine ⟨tc c n q N, 6 + (q + N), rest, tc_ge c n q N, by omega, ?_⟩
  rw [← hr]; exact fun i hi => lap_turn h N i hi

/-! ## Bit strings -/
/-- bit `t` becomes the three blocks `1 + 3t ..`: joint `V` joint (`true`) or `V` joint joint (`false`),
which have the same length on every lap -/
def enc (bs : List Bool) (i : Int) : Bool :=
  if 1 ≤ i ∧ i ≤ 3 * (bs.length : Int) then
    let b := bs.getD ((i - 1) / 3).toNat false
    if (i - 1) % 3 = 0 then b else if (i - 1) % 3 = 1 then !b else true
  else false
theorem enc0 (bs : List Bool) (t : Nat) (h : t < bs.length) :
    enc bs (3 * (t : Int) + 1) = bs.getD t false ∧ enc bs (3 * (t : Int) + 1 + 1) = !bs.getD t false ∧
      enc bs (3 * (t : Int) + 1 + 1 + 1) = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [enc, ite_eq_left (by omega)]
    simp only
    rw [ite_eq_left (by omega), show ((3 * (t : Int) + 1 - 1) / 3).toNat = t by omega]
  · rw [enc, ite_eq_left (by omega)]
    simp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show ((3 * (t : Int) + 1 + 1 - 1) / 3).toNat = t by omega]
  · rw [enc, ite_eq_left (by omega)]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem enc_out (bs : List Bool) (i : Int) (h : ¬ (1 ≤ i ∧ i ≤ 3 * (bs.length : Int))) : enc bs i = false :=
  ite_eq_right h
theorem enc_X (bs : List Bool) : ∀ t : Nat, t ≤ bs.length → X (enc bs) (3 * (t : Int) + 1) = -4 - 16 * t
  | 0, _ => by
    have h := X_succ (enc bs) 0
    rw [enc_out bs 0 (by omega)] at h; exact h
  | t + 1, ht => by
    have ih := enc_X bs t (by omega)
    obtain ⟨e1, e2, e3⟩ := enc0 bs t (by omega)
    have h1 := X_succ (enc bs) (3 * (t : Int) + 1)
    have h2 := X_succ (enc bs) (3 * (t : Int) + 1 + 1)
    have h3 := X_succ (enc bs) (3 * (t : Int) + 1 + 1 + 1)
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    rw [show 3 * ((t + 1 : Nat) : Int) + 1 = 3 * (t : Int) + 1 + 1 + 1 + 1 by omega]
    cases hb : bs.getD t false <;> rw [hb] at h1 h2 <;> simp [wid] at h1 h2 h3 <;> omega
theorem enc_pat (bs : List Bool) : Pat (enc bs) (3 * bs.length + 2) (4 * bs.length + 2) := by
  refine ⟨by omega, fun i hi => ?_, ?_⟩
  · have : 1 ≤ i ∧ i ≤ 3 * (bs.length : Int) := Classical.byContradiction fun g => by
      rw [enc_out bs i g] at hi; cases hi
    omega
  · have h1 := enc_X bs bs.length (Nat.le_refl _)
    have h2 := X_succ (enc bs) (3 * (bs.length : Int) + 1)
    rw [enc_out bs _ (by omega)] at h2
    have : wid false = 4 := rfl
    rw [show ((3 * bs.length + 2 : Nat) : Int) = 3 * (bs.length : Int) + 1 + 1 by omega]; omega
/-- length of the three blocks of a bit -/
def bl (e : Bool) : Nat := 32 + 2 * (word e true).length
theorem enc_len (e) (bs : List Bool) : ∀ t, t ≤ bs.length → (toks e (enc bs) (3 * t + 1)).length = 32 + t * bl e
  | 0, _ => by
    show ([] ++ word e (enc bs ((0 : Nat) : Int))).length = _
    rw [enc_out bs _ (by omega), Nat.zero_mul]; rfl
  | t + 1, ht => by
    have ih := enc_len e bs t (by omega)
    obtain ⟨e1, e2, e3⟩ := enc0 bs t (by omega)
    rw [show 3 * (t + 1) + 1 = 3 * t + 1 + 1 + 1 + 1 by omega]
    rw [toks_succ, toks_succ, toks_succ]
    simp only [List.length_append, ih]
    rw [show ((3 * t + 1 : Nat) : Int) = 3 * (t : Int) + 1 by omega,
      show ((3 * t + 1 + 1 : Nat) : Int) = 3 * (t : Int) + 1 + 1 by omega,
      show ((3 * t + 1 + 1 + 1 : Nat) : Int) = 3 * (t : Int) + 1 + 1 + 1 by omega, e1, e2, e3, Nat.succ_mul]
    have hv : (word e false).length = 32 := rfl
    cases bs.getD t false <;> simp only [Bool.not_true, Bool.not_false, bl] <;> omega
theorem enc_len' (e) (bs : List Bool) : (toks e (enc bs) (3 * bs.length + 2)).length = 64 + bs.length * bl e := by
  have h := enc_len e bs bs.length (Nat.le_refl _)
  rw [toks, List.length_append, h, enc_out bs _ (by omega)]
  have hv : (word e false).length = 32 := rfl
  omega
/-- length of changed lap `j`; it depends on the number `N` of bits only -/
def lapLen (N j : Nat) : Nat :=
  let q := 4 * N + 2
  (pre (q + j)).length + (64 + N * bl false) + (mid (q + j) q).length + (64 + N * bl true) + (post (q + j) q).length
/-- starting time of changed lap `j` -/
def lapTime (N : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => lapTime N j + lapLen N j
theorem tc_enc (bs : List Bool) : ∀ j, tc (enc bs) (3 * bs.length + 2) (4 * bs.length + 2) j = lapTime bs.length j
  | 0 => rfl
  | j + 1 => by
    rw [tc, tc_enc bs j, lapTime, lapLen, lapC]
    simp only [List.length_append, enc_len']; omega
/-- the time in lap `j` at which the turn is decided by bit `t` -/
def readTime (N j t : Nat) : Nat := lapTime N j + ((pre (4 * N + 2 + j)).length + (32 + t * bl false + 6))
theorem toks_split (e c) (i : Nat) : ∀ d : Nat, ∃ rest, toks e c (i + 1 + d) = toks e c i ++ (word e (c i) ++ rest)
  | 0 => ⟨[], by simp [toks]⟩
  | d + 1 => by
    obtain ⟨rest, h⟩ := toks_split e c i d
    refine ⟨rest ++ word e (c (i + 1 + d : Nat)), ?_⟩
    rw [← Nat.add_assoc, toks, h]; simp only [List.append_assoc]
theorem read_turn (bs : List Bool) (j t : Nat) (ht : t < bs.length) :
    let s := start' (enc bs) (4 * bs.length + 2)
    let u := readTime bs.length j t
    (run u s).black (run u s).x (run u s).y = !bs.getD t false := by
  intro s u
  obtain ⟨rest, h⟩ := toks_split false (enc bs) (3 * t + 1) (3 * bs.length - 3 * t)
  rw [show 3 * t + 1 + 1 + (3 * bs.length - 3 * t) = 3 * bs.length + 2 by omega,
    show ((3 * t + 1 : Nat) : Int) = 3 * (t : Int) + 1 by omega, (enc0 bs t ht).1] at h
  have hl : lapC (enc bs) (3 * bs.length + 2) (4 * bs.length + 2) (4 * bs.length + 2 + j)
      = (pre (4 * bs.length + 2 + j) ++ toks false (enc bs) (3 * t + 1)) ++ (word false (bs.getD t false) ++ (rest ++
        (mid (4 * bs.length + 2 + j) (4 * bs.length + 2) ++ (toks true (enc bs) (3 * bs.length + 2) ++
          post (4 * bs.length + 2 + j) (4 * bs.length + 2))))) := by
    rw [lapC, h]; simp only [List.append_assoc]
  have hw : ∀ b : Bool, 6 < (word false b).length ∧ (word false b)[6]? = some (!b) := by decide
  have hn : (pre (4 * bs.length + 2 + j) ++ toks false (enc bs) (3 * t + 1)).length
      = (pre (4 * bs.length + 2 + j)).length + (32 + t * bl false) := by
    rw [List.length_append, enc_len false bs t (by omega)]
  have hi : (pre (4 * bs.length + 2 + j)).length + (32 + t * bl false + 6)
      < (lapC (enc bs) (3 * bs.length + 2) (4 * bs.length + 2) (4 * bs.length + 2 + j)).length := by
    have := (hw (bs.getD t false)).1
    rw [hl, List.length_append, hn, List.length_append]; omega
  have h1 := lap_turn (enc_pat bs) j _ hi
  rw [tc_enc] at h1
  refine h1.trans ?_
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi, hl, List.getElem?_append_right (by omega), hn,
    show (pre (4 * bs.length + 2 + j)).length + (32 + t * bl false + 6)
      - ((pre (4 * bs.length + 2 + j)).length + (32 + t * bl false)) = 6 by omega,
    List.getElem?_append_left (hw _).1, (hw _).2]
theorem read_board (bs : List Bool) (j t : Nat) (ht : t < bs.length) :
    (run (lapTime bs.length j) (start' (enc bs) (4 * bs.length + 2))).black
      (-11 - 16 * t) (37 + 16 * bs.length + 4 * j) = !bs.getD t false := by
  have h := (laps (enc_pat bs) j).1
  rw [tc_enc] at h
  rw [h.on _ _ ⟨⟨by omega, by omega⟩, by omega⟩, wallAt, ← (enc0 bs t ht).1]
  have h1 := read_even (enc bs) (4 * bs.length + 2 + j : Nat) (3 * (t : Int) + 1)
  rw [enc_X bs t (by omega)] at h1
  rw [← h1]; congr 1 <;> omega
theorem lapLen_big (N j t : Nat) (ht : t < N) :
    (pre (4 * N + 2 + j)).length + (32 + t * bl false + 6) < lapLen N j := by
  have h : t * bl false + bl false ≤ N * bl false := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
  have hb : bl false = 120 := rfl
  simp only [lapLen]; omega

/-- **Finite starts that store any bit string for ever.**
For every number `N` of bits there are lap times `T` and reading times `U` (independent of the bits)
such that every string `bs` of `N` bits has a finite start (black squares `cells`, ant at
`(41 + 16 N, 4)` facing east) from which Langton's ant
1. never becomes periodic in its turns, for any period: it never enters a highway;
2. at every lap time `T j` the square `(-11 - 16 t, 37 + 16 N + 4 j)` is white exactly if bit `t` is 1;
3. at time `U j t`, in lap `j`, the ant turns right exactly if bit `t` is 1. -/
theorem spiral_memory (N : Nat) :
    ∃ (T : Nat → Nat) (U : Nat → Nat → Nat),
      (∀ j t, t < N → T j ≤ U j t ∧ U j t < T (j + 1)) ∧ (∀ j, T j < T (j + 1)) ∧
      ∀ bs : List Bool, bs.length = N → ∃ cells : List (Int × Int),
        let s : State := { black := fun a b => cells.contains (a, b), x := 41 + 16 * N, y := 4, dx := 1, dy := 0 }
        let turn : Nat → Bool := fun t => (run t s).black (run t s).x (run t s).y
        (∀ P, 0 < P → ¬ ∃ M, ∀ t, M ≤ t → turn (t + P) = turn t) ∧
        (∀ j t, t < N → (run (T j) s).black (-11 - 16 * t) (37 + 16 * N + 4 * j) = !bs.getD t false) ∧
        (∀ j t, t < N → turn (U j t) = !bs.getD t false) := by
  refine ⟨lapTime N, readTime N, fun j t ht => ?_, fun j => ?_, fun bs hbs => ?_⟩
  · have := lapLen_big N j t ht
    rw [readTime, lapTime]; omega
  · rw [lapTime, lapLen]; omega
  · subst hbs
    obtain ⟨l, hl⟩ := start_fin (enc bs) (4 * bs.length + 2)
    refine ⟨l, ?_⟩
    have hs : ({ black := fun a b => l.contains (a, b), x := 41 + 16 * bs.length, y := 4, dx := 1, dy := 0 } : State)
        = start' (enc bs) (4 * bs.length + 2) := by
      obtain ⟨p1, p2, p3, p4⟩ := (inv (4 * bs.length + 2)).pos
      have hb : (fun a b => l.contains (a, b)) = (start' (enc bs) (4 * bs.length + 2)).black := by
        funext a b; exact (hl a b).symm
      rw [hb]
      have e1 : (start' (enc bs) (4 * bs.length + 2)).x = 41 + 16 * bs.length := by
        show (Z _).x = _; rw [p1]; omega
      have e2 : (start' (enc bs) (4 * bs.length + 2)).y = 4 := by show (Z _).y = _; rw [p2]; omega
      have e3 : (start' (enc bs) (4 * bs.length + 2)).dx = 1 := p3
      have e4 : (start' (enc bs) (4 * bs.length + 2)).dy = 0 := p4
      rw [← e1, ← e2, ← e3, ← e4]
    intro s turn
    have hs' : s = start' (enc bs) (4 * bs.length + 2) := hs
    simp only [turn, hs']
    exact ⟨fun P hP => changed_not_periodic (enc_pat bs) P hP, read_board bs, read_turn bs⟩
end WallMemory
