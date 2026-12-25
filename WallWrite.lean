import WallMemoryFinite
/-
Writing on a wall during the run.

Take the run of the 12-square spiral (`TwelveSquareSpiral`, P. Cai / offroad-ant).  One of its walls is
divided into slots of six clean blocks `V`.  At the start of a double lap three squares of a slot are
flipped from outside.  After three double laps the slot is `V J J V V` (a double joint) instead of
`V V V V V V`, and stays like this for ever.  Three other flips turn `V J J V V` into `V J V J V`, and
three more turn this back.  All slots can be used at the same time and independently.

* `write_once`, `write_sparse`: one round of flips at a fixed time, three for each set bit, stores any bit string for ever.
* `write_balanced`: with two slots for a bit, all times depend on the number of bits only.
* `toggle_tape`: any slot can be switched again and again; each switch takes three flips.
* `rewritable`: strings `u 0, u 1, ...` are written one over the other, for ever.

A slot is a finite machine with 12 states (`tab`): the colours of its squares and the turns of the ant,
for the two passes of a double lap.  The kernel checks the 24 passes (`tab_ok`); the rest is gluing.
Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
set_option exponentiation.threshold 13000
namespace WallWrite
open Langton WallMemory

/-! ## The slot machine -/
/-- a pass over one slot: known depth, colours before the pass, turns (bits of a number) and their number -/
structure Half where
  dep : Nat
  bits : Nat
  wn : Nat
  len : Nat
/-- the turns of a pass -/
def Half.w (h : Half) : List Bool := (List.range h.len).map h.wn.testBit
/-- colour of the square `(x, y)` of the slot: columns `-24 .. -1`, rows from `-9`, white from row 2 on -/
def Half.c (h : Half) (x y : Int) : Bool := h.bits.testBit ((y + 9) * 24 + (x + 24)).toNat
/-- the 12 states: 0 clean, 1 `V J J V V`, 2 `V J V J V`; 3-5, 6-8, 9-11 lead from 0 to 1, 1 to 2, 2 to 1.
For each: the pass on an even lap and the pass on an odd lap -/
def tab : List (Half × Half) := [
  (⟨6, 0xccccc0fffff0ccccc0000000000000000000000000000000, 0x5e17a1e85e17a1e85e17a1e85e17a1e85e17a1e85e17a1e8, 192⟩,
   ⟨4, 0x333330fffff0333330000000000000000000000000000000, 0x5e17a1e85e17a1e85e17a1e85e17a1e85e17a1e85e17a1e8, 192⟩),
  (⟨6, 0xcf3cc0f3cff0c30cc05b68007ff800000000000000000000, 0x5e17a1e85e17a1e85e17a13cf285e17a13cf285e17a1e8, 184⟩,
   ⟨6, 0x30c330e79ff02493300c3000000000000000000000000000, 0x5e17a1e85e17a1e8586f085421e85a121e8586f085421e85a121e85e17a1e8, 248⟩),
  (⟨6, 0xcf33c0f3fcf0c330c05a16807e1f80000000000000000000, 0x5e17a1e85e17a13cf285e17a1e85e17a13cf285e17a1e8, 184⟩,
   ⟨6, 0x30cc30e7f9f024c9300c0300000000000000000000000000, 0x5e17a1e8586f085421e85a121e85e17a1e8586f085421e85a121e85e17a1e8, 248⟩),
  (⟨6, 0x1000cc4cc0fffff0cc4cc0000000000000000000000000000000, 0x5e17a1e85e17a1e85e17a1ea1785ef085e17a1e85e17a1e8, 192⟩,
   ⟨8, 0x600033c330fc7ff0301330006000004000000000000000000000, 0x5e17a1e85e17a1e8586f0852f085861a1ef7842f0859e6193cb285e17a1e85e17a1e8, 276⟩),
  (⟨9, 0xcf3cc0fccff0c90cc002e800071800072000040000024000, 0x5e17a1e85e17a1e85e17a13cf285e1210f5e10bc26196f0a1e85e17a1e8, 236⟩,
   ⟨6, 0x30c330ff9ff03c93301e30002d0000000000000000000000, 0x5e17a1e85e17a1e8586f085421e85a121e85ef085e17a1e85e17a1e8, 224⟩),
  (⟨4, 0xcf3cc0f3cff0c30cc0000000000000000000000000000000, 0x5e17a1e85e17a1e85e17a13cf285e17a13cf285e17a1e8, 184⟩,
   ⟨6, 0x30c330e79ff02493300c3000000000000000000000000000, 0x5e17a1e85e17a1e8586f085421e85a121e8586f085421e85a121e85e17a1e8, 248⟩),
  (⟨4, 0x80000000cf34c0f3cbf0c30cc0000000000000000000000000000000, 0x5e17a1e85e17a1ebc21785e1285e17a13cf285e17a1e8, 180⟩,
   ⟨6, 0x60030c9b0e793f024c1300c6200000c00000000000000000000, 0x5e17a1ebc21785bd7bc2f421e85421e843d0a121e8586f085421e85a121e85e17a1e8, 276⟩),
  (⟨6, 0x180cf3240f3fcf0c338c05b42807fc000000000000000000000, 0x5e17a1e85e143d86bc285e17a1e85e17a13cf285e17a1e8, 188⟩,
   ⟨6, 0x30cc30e7f9f024c9300c0300000980000000000000000000, 0x5e17a1e8586f085421e85a121e85e17a1e8586f085421e85a121e85e17a1e8, 248⟩),
  (⟨4, 0xcf33c0f3fcf0c330c0000000000000000000000000000000, 0x5e17a1e85e17a13cf285e17a1e85e17a13cf285e17a1e8, 184⟩,
   ⟨6, 0x30cc30e7f9f024c9300c0300000000000000000000000000, 0x5e17a1e8586f085421e85a121e85e17a1e8586f085421e85a121e85e17a1e8, 248⟩),
  (⟨4, 0x1100000400cf33c0f3fcf0c330c0000000000000000000000000000000, 0x5e17a1e85e17a13cf2de17a1e85e17a13cf285e17a1e8, 180⟩,
   ⟨6, 0x30d130e7f1f024c9300c0300000000000000000000000000, 0x5e17a1e85e143d86f0b0de10bc21785e17a1e8586f085421e85a121e85e17a1e8, 260⟩),
  (⟨8, 0x1800cf24c0f3c3f0c322c05a34007e06003c0300180600000000, 0x5e17a1e85e17a1e85e153cf217842f085ef085861af0bc285e17a13cf285e17a1e8, 268⟩,
   ⟨6, 0x30c330e79ff02493300c6000008e00000000000000000000, 0x5e17a1e85e17a1e8586f085421eda121e8586f085421e85a121e85e17a1e8, 244⟩),
  (⟨4, 0xcf3cc0f3cff0c30cc0000000000000000000000000000000, 0x5e17a1e85e17a1e85e17a13cf285e17a13cf285e17a1e8, 184⟩,
   ⟨6, 0x30c330e79ff02493300c3000000000000000000000000000, 0x5e17a1e85e17a1e8586f085421e85a121e8586f085421e85a121e85e17a1e8, 248⟩)]
def dflt : Half := ⟨0, 0, 0, 0⟩
def H0 (σ : Nat) : Half := (tab.getD σ (dflt, dflt)).1
def H1 (σ : Nat) : Half := (tab.getD σ (dflt, dflt)).2
/-- the state after one double lap -/
def nx (σ : Nat) : Nat := [0, 1, 2, 4, 5, 1, 7, 8, 2, 10, 11, 1].getD σ 0
/-- the three squares to flip in the states 0, 1, 2, and the state that they give -/
def mv (σ : Nat) : List (Int × Int) :=
  [[(-9, -4), (-9, -2), (-12, -1)], [(-13, -2), (-14, -3), (-17, 0)], [(-12, 0), (-14, -1), (-16, 0)]].getD σ []
def mt (σ : Nat) : Nat := 3 + 3 * σ
/-- inner columns of a slot -/
def inn (x : Int) : Bool := decide (-20 ≤ x ∧ x ≤ -1)

/-- all that is needed of one pass over one slot, starting at `(s, 0)` -/
def okH (s : Int) (h h' : Half) : Bool :=
  let E := ev h.w s 0 0 1
  fin h.w s 0 0 1 == (s - 24, 0, 0, 1) && decide (h.dep ≤ 9) && decide (h'.dep ≤ h.dep + 2) &&
  decide (h.bits < 2 ^ 264) && decide (h'.bits < 2 ^ 264) &&
  E.all (fun e => decide (-24 ≤ e.1 ∧ e.1 ≤ 3 ∧ -(h.dep : Int) ≤ e.2.1 ∧ e.2.1 ≤ 1)) &&
  E.filter (fun e => !inn e.1) == (ev (reps 6) s 0 0 1).filter (fun e => !inn e.1) &&
  (List.range 20).all fun i => let x := -(i : Int) - 1
    let F := E.filter fun e => decide (e.1 = x)
    (List.range 13).all fun j => let y := (j : Int) - 9
      decide (y < -(h.dep : Int)) ||
        (good (h.c x y) (vl F x y) && (decide (y - 2 < -(h'.dep : Int)) || par (h.c x y) (vl F x y) == h'.c x (y - 2)))
theorem tab_ok : ∀ σ < 12, okH 0 (H0 σ) (H1 σ) = true ∧ okH 2 (H1 σ) (H0 (nx σ)) = true := by decide +kernel
theorem nx_lt : ∀ σ < 12, nx σ < 12 := by decide
/-- the flips lead from one state to the other -/
def okF (σ : Nat) : Bool :=
  decide ((H0 (mt σ)).dep ≤ (H0 σ).dep) && (mv σ).all (fun p => inn p.1 && decide (-9 ≤ p.2 ∧ p.2 ≤ 0)) &&
  (List.range 20).all fun i => let x := -(i : Int) - 1
    (List.range 13).all fun j => let y := (j : Int) - 9
      decide (y < -((H0 (mt σ)).dep : Int)) || (H0 (mt σ)).c x y == xor ((H0 σ).c x y) ((mv σ).contains (x, y))
theorem mv_ok : ∀ σ < 3, okF σ = true ∧ mt σ < 12 := by decide +kernel

theorem c_high {h : Half} (hb : h.bits < 2 ^ 264) {x y : Int} (hx : -24 ≤ x) (hy : 2 ≤ y) : h.c x y = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
theorem vl_filter (p : Ev → Bool) (l : List Ev) (a b : Int) (h : ∀ e, e.1 = a → p e = true) :
    vl (l.filter p) a b = vl l a b := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨x, y, t⟩ := e
    by_cases hx : x = a
    · rw [List.filter_cons_of_pos (h _ hx), vl_cons, vl_cons, ih]
    · rw [vl_cons, ite_eq_right (fun g => hx g.1), ← ih]
      by_cases hp : p (x, y, t) = true
      · rw [List.filter_cons_of_pos hp, vl_cons, ite_eq_right (fun g => hx g.1)]
      · rw [List.filter_cons_of_neg hp]

/-- turns at `(x, y)` in a pass over one slot -/
def vs (s : Int) (h : Half) (x y : Int) : List Bool := vl (ev h.w s 0 0 1) x y
/-- what `okH` says -/
structure OkH (s : Int) (h h' : Half) : Prop where
  en : fin h.w s 0 0 1 = (s - 24, 0, 0, 1)
  d9 : h.dep ≤ 9
  dd : h'.dep ≤ h.dep + 2
  bd : ∀ x y, vs s h x y ≠ [] → -24 ≤ x ∧ x ≤ 3 ∧ -(h.dep : Int) ≤ y ∧ y ≤ 1
  out : ∀ x y, inn x = false → vs s h x y = vl (ev (reps 6) s 0 0 1) x y
  cell : ∀ x y, inn x = true → -(h.dep : Int) ≤ y → good (h.c x y) (vs s h x y) = true ∧
    (-(h'.dep : Int) ≤ y - 2 → par (h.c x y) (vs s h x y) = h'.c x (y - 2))
theorem okH_spec {s h h'} (hk : okH s h h' = true) : OkH s h h' := by
  simp only [okH, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hk
  have bd : ∀ x y, vs s h x y ≠ [] → -24 ≤ x ∧ x ≤ 3 ∧ -(h.dep : Int) ≤ y ∧ y ≤ 1 := by
    intro x y hv
    refine Classical.byContradiction fun g => hv (vl_none fun e he hz => g ?_)
    have := h6 e he
    rw [← hz.1, ← hz.2]; exact this
  refine ⟨h1, h2, h3, bd, fun x y hx => ?_, fun x y hx hy => ?_⟩
  · have hp : ∀ e : Ev, e.1 = x → (fun e : Ev => !inn e.1) e = true := by
      intro e he; simp only [he, hx, Bool.not_false]
    rw [vs, ← vl_filter _ _ _ _ hp, h7, vl_filter _ _ _ _ hp]
  · simp only [inn, decide_eq_true_eq] at hx
    by_cases hy4 : y < 4
    · have h9 := h8 (-x - 1).toNat (List.mem_range.2 (by omega)) (y + 9).toNat (List.mem_range.2 (by omega))
      rw [show -(((-x - 1).toNat : Nat) : Int) - 1 = x by omega, show (((y + 9).toNat : Nat) : Int) - 9 = y by omega,
        vl_filter _ _ _ _ (fun e he => decide_eq_true he)] at h9
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h9
      rcases h9 with h9 | h9
      · omega
      · exact ⟨h9.1, fun g => h9.2.resolve_left (by omega)⟩
    · have hv : vs s h x y = [] := Classical.byContradiction fun g => by have := bd x y g; omega
      rw [hv, c_high h4 (by omega) (by omega), c_high h5 (by omega) (by omega)]
      exact ⟨rfl, fun _ => rfl⟩

/-! ## Many slots -/
def cv (f : Nat → List Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => cv f n ++ f n
theorem cv_congr {f g : Nat → List Bool} : ∀ {n}, (∀ t < n, f t = g t) → cv f n = cv g n
  | 0, _ => rfl
  | n + 1, h => by rw [cv, cv, cv_congr fun t ht => h t (by omega), h n (by omega)]
theorem cv_nil {f : Nat → List Bool} : ∀ {n}, (∀ t < n, f t = []) → cv f n = []
  | 0, _ => rfl
  | n + 1, h => by rw [cv, cv_nil fun t ht => h t (by omega), h n (by omega)]; rfl
theorem cv_one {f : Nat → List Bool} {t : Nat} : ∀ {n}, t < n → (∀ i < n, i ≠ t → f i = []) → cv f n = f t
  | n + 1, ht, h => by
    by_cases hn : t = n
    · subst hn; rw [cv, cv_nil fun i hi => h i (by omega) (by omega)]; rfl
    · rw [cv, cv_one (by omega) fun i hi => h i (by omega), h n (by omega) (Ne.symm hn), List.append_nil]
theorem cv_reps : ∀ n, cv (fun _ => reps 6) n = reps (6 * n)
  | 0 => rfl
  | n + 1 => by rw [cv, cv_reps n, ← reps_add]; rfl
theorem cv_ev {w : Nat → List Bool} {s : Int} (x0 y0 : Int) : ∀ n, (∀ t < n, fin (w t) s 0 0 1 = (s - 24, 0, 0, 1)) →
    fin (cv w n) (x0 + s) y0 0 1 = (x0 - 24 * n + s, y0, 0, 1) ∧
    ∀ a b, vl (ev (cv w n) (x0 + s) y0 0 1) a b = cv (fun t => vl (ev (w t) s 0 0 1) (a - x0 + 24 * t) (b - y0)) n
  | 0, _ => ⟨by simp only [cv, fin, Prod.mk.injEq, and_true]; omega, fun _ _ => rfl⟩
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := cv_ev x0 y0 n fun t ht => h t (by omega)
    have e1 := ev_shift (w n) s 0 0 1 (x0 - 24 * n) y0
    have e2 := fin_shift (w n) s 0 0 1 (x0 - 24 * n) y0
    rw [Int.zero_add, show s + (x0 - 24 * (n : Int)) = x0 - 24 * n + s by omega] at e1 e2
    constructor
    · rw [cv, fin_append, h1, e2, h n (by omega)]
      simp only [Prod.mk.injEq, and_true]; omega
    · intro a b
      rw [cv, ev_append, vl_append, h2, h1, cv, e1, vl_shift]
      congr 2; omega

/-- the inner columns of the slots `0 .. N - 1`, from row `r` on -/
def DS (N : Nat) (r : Int) (a b : Int) : Prop := (∃ t < N, inn (a + 5 + 24 * (t : Int)) = true) ∧ r ≤ b
theorem DS_sub {N r a b} (h : DS N r a b) : D (6 * N) r a b := by
  obtain ⟨⟨t, ht, h1⟩, h2⟩ := h
  simp only [inn, decide_eq_true_eq] at h1
  simp only [D, Cols]; omega
theorem av_mono {E E' : Int → Int → Prop} {w x y dx dy x' y' dx' dy'} (h : Av E w x y dx dy x' y' dx' dy')
    (hs : ∀ a b, E' a b → E a b) : Av E' w x y dx dy x' y' dx' dy' :=
  ⟨h.end_, fun e he g => h.av e he (hs _ _ g)⟩
/-- the board of the slots: slot `t` looks as in `H t`, before pass `k` -/
def Win (N : Nat) (k : Int) (H : Nat → Half) (z : State) : Prop :=
  ∀ t < N, ∀ x y, inn x = true → -((H t).dep : Int) ≤ y → z.black (x - 5 - 24 * t) (33 + 2 * k + y) = (H t).c x y
theorem self {E g z z'} (h : Rl E g z z') : Rl E z'.black z z' := ⟨h.px, h.py, h.pdx, h.pdy, h.off, fun _ _ _ => rfl⟩
theorem Win.keep {N r k H g z z'} (h : Win N k H z) (hR : Rl (DS N r) z.black g z')
    (hr : ∀ t < N, r + (H t).dep ≤ 33 + 2 * k) : Win N k H z' := by
  intro t ht x y hx hy
  have := hr t ht
  rw [hR.on _ _ ⟨⟨t, ht, by rw [show x - 5 - 24 * (t : Int) + 5 + 24 * t = x by omega]; exact hx⟩, by omega⟩]
  exact h t ht x y hx hy
/-- **one pass over all slots at once** -/
theorem pass_all {N : Nat} {r k s : Int} {H H' : Nat → Half} (hs : s = sx k) (hk : ∀ t < N, OkH s (H t) (H' t))
    (hr : r + 9 ≤ 33 + 2 * k) {z z' : State} (hR : Rl (DS N r) z'.black z z') (hW : Win N k H z')
    (hp : z.x = -5 + s ∧ z.y = 33 + 2 * k ∧ z.dx = 0 ∧ z.dy = 1) (hw : foll (reps (6 * N)) z) :
    let w := cv (fun t => (H t).w) N
    foll w z' ∧ Rl (DS N r) (run w.length z').black (run (reps (6 * N)).length z) (run w.length z') ∧
      Win N (k + 1) H' (run w.length z') := by
  intro w
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨c1, c2⟩ := cv_ev (w := fun t => (H t).w) (s := s) (-5) (33 + 2 * k) N fun t ht => (hk t ht).en
  have s02 : s = 0 ∨ s = 2 := by rw [hs, sx]; split <;> simp
  obtain ⟨d1, d2⟩ := cv_ev (w := fun _ => reps 6) (s := s) (-5) (33 + 2 * k) N fun t ht => by
    rcases s02 with g | g <;> rw [g] <;> decide +kernel
  rw [cv_reps] at d1 d2
  have e1 : evS w z' = ev w (-5 + s) (33 + 2 * k) 0 1 := by rw [evS, hR.px, hR.py, hR.pdx, hR.pdy, p1, p2, p3, p4]
  have e2 : evS (reps (6 * N)) z = ev (reps (6 * N)) (-5 + s) (33 + 2 * k) 0 1 := by rw [evS, p1, p2, p3, p4]
  have f1 : finS w z' = fin w (-5 + s) (33 + 2 * k) 0 1 := by rw [finS, hR.px, hR.py, hR.pdx, hR.pdy, p1, p2, p3, p4]
  have f2 : finS (reps (6 * N)) z = fin (reps (6 * N)) (-5 + s) (33 + 2 * k) 0 1 := by rw [finS, p1, p2, p3, p4]
  have inside : ∀ t < N, ∀ x y, inn x = true →
      vl (evS w z') (x - 5 - 24 * t) (33 + 2 * k + y) = vs s (H t) x y := by
    intro t ht x y hx
    simp only [inn, decide_eq_true_eq] at hx
    rw [e1, c2, cv_one ht]
    · rw [vs]; congr 1 <;> omega
    · intro i hi hne
      exact Classical.byContradiction fun g => by have := (hk i hi).bd _ _ g; omega
  have key := hR.go (w := reps (6 * N)) (w' := w) (g' := fun a b => par (z'.black a b) (vl (evS w z') a b)) hw
    (fun a b hd => ?_) (fun a b hd => ?_) (by rw [f1, f2, c1, d1])
  · refine ⟨key.1, self key.2, fun t ht x y hx hy => ?_⟩
    have o := hk t ht
    have hd := o.dd; have h9 := o.d9
    have h1 : DS N r (x - 5 - 24 * (t : Int)) (33 + 2 * (k + 1) + y) :=
      ⟨⟨t, ht, by rw [show x - 5 - 24 * (t : Int) + 5 + 24 * t = x by omega]; exact hx⟩, by omega⟩
    rw [key.2.on _ _ h1, show 33 + 2 * (k + 1) + y = 33 + 2 * k + (y + 2) by omega, inside t ht _ _ hx,
      hW t ht x (y + 2) hx (by omega), (o.cell x (y + 2) hx (by omega)).2 (by omega)]
    congr 1; omega
  · rw [e1, e2, c2, d2]
    refine cv_congr fun t ht => ?_
    have o := hk t ht; have h9 := o.d9
    show vs s (H t) _ _ = _
    by_cases hb : r ≤ b
    · apply o.out
      cases hi : inn (a - -5 + 24 * (t : Int)) with
      | false => rfl
      | true => exact absurd ⟨⟨t, ht, by rw [show a + 5 + 24 * (t : Int) = a - -5 + 24 * t by omega]; exact hi⟩, hb⟩ hd
    · have h6 : ∀ x y, vl (ev (reps 6) s 0 0 1) x y ≠ [] → -6 ≤ y := by
        intro x y hv
        refine Classical.byContradiction fun g => hv (vl_none fun e he hz => g ?_)
        have : ∀ e ∈ ev (reps 6) s 0 0 1, -6 ≤ e.2.1 := by rcases s02 with g | g <;> rw [g] <;> decide +kernel
        rw [← hz.2]; exact this e he
      rw [Classical.byContradiction fun g => absurd (o.bd _ _ g) (by omega),
        Classical.byContradiction fun g => absurd (h6 _ _ g) (by omega)]
  · refine ⟨?_, rfl⟩
    obtain ⟨⟨t, ht, hx⟩, hb⟩ := hd
    have := inside t ht (a + 5 + 24 * t) (b - 33 - 2 * k) hx
    rw [show a + 5 + 24 * (t : Int) - 5 - 24 * t = a by omega, show 33 + 2 * k + (b - 33 - 2 * k) = b by omega] at this
    rw [this]
    by_cases hy : -((H t).dep : Int) ≤ b - 33 - 2 * k
    · have h1 := hW t ht _ _ hx hy
      rw [show a + 5 + 24 * (t : Int) - 5 - 24 * t = a by omega, show 33 + 2 * k + (b - 33 - 2 * k) = b by omega] at h1
      rw [h1]; exact ((hk t ht).cell _ _ hx hy).1
    · rw [Classical.byContradiction fun g => absurd ((hk t ht).bd _ _ g) (by omega)]; rfl

/-! ## One double lap -/
/-- the turns of double lap `m` when slot `t` is in state `st t` -/
def lapT (N : Nat) (st : Nat → Nat) (m : Nat) : List Bool :=
  pre m ++ (cv (fun t => (H0 (st t)).w) N ++ (mid m (6 * N) ++ (cv (fun t => (H1 (st t)).w) N ++ post m (6 * N))))
/-- `z'` is the spiral before double lap `m`, but with the slots in the states `st` -/
structure Good (N : Nat) (r : Int) (m : Nat) (st : Nat → Nat) (z' : State) : Prop where
  lt : ∀ t < N, st t < 12
  rl : Rl (DS N r) z'.black (Z m) z'
  win : Win N (2 * m) (fun t => H0 (st t)) z'
theorem Good.lap {N r m st z'} (h : Good N r m st z') (hm : 6 * N ≤ m) (hr : 27 ≤ r) (hr' : r ≤ 24 + 4 * m) :
    foll (lapT N st m) z' ∧ Good N r (m + 1) (fun t => nx (st t)) (run (lapT N st m).length z') := by
  have hf := (inv m).fol
  obtain ⟨q1, q2, q3, q4⟩ := (inv m).pos
  rw [lapW_split hm, WallMemory.foll_append, WallMemory.foll_append, WallMemory.foll_append, WallMemory.foll_append] at hf
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  have o0 : odd (2 * (m : Int)) = false := by unfold odd; apply decide_eq_false; omega
  have o1 : odd (2 * (m : Int) + 1) = true := by unfold odd; apply decide_eq_true; omega
  have s0 : 0 = sx (2 * (m : Int)) := by rw [sx, o0]; rfl
  have s1 : 2 = sx (2 * (m : Int) + 1) := by rw [sx, o1]; rfl
  have k0 : ∀ t < N, OkH 0 (H0 (st t)) (H1 (st t)) := fun t ht => okH_spec (tab_ok _ (h.lt t ht)).1
  have k1 : ∀ t < N, OkH 2 (H1 (st t)) (H0 (nx (st t))) := fun t ht => okH_spec (tab_ok _ (h.lt t ht)).2
  have sub : ∀ a b, DS N r a b → D (6 * N) r a b := fun a b => DS_sub
  obtain ⟨a1, r1, p1⟩ := h.rl.av f1 ⟨by rw [q1]; omega, by rw [q2]; omega, q3, q4⟩ (av_mono (av_pre hm hr) sub)
  have w1 := h.win.keep r1 (fun t ht => by have := (k0 t ht).d9; omega)
  obtain ⟨a2, r2, w2⟩ := pass_all s0 k0 (by omega) (self r1) w1 ⟨by rw [p1.1]; omega, by rw [p1.2.1]; omega, p1.2.2⟩ f2
  have p2 := reps_end (6 * N) f2 p1
  obtain ⟨a3, r3, p3⟩ := r2.av f3 p2 (av_mono (av_mid hm hr) sub)
  have w3 := w2.keep r3 (fun t ht => by have := (k1 t ht).d9; omega)
  obtain ⟨a4, r4, w4⟩ := pass_all s1 k1 (by omega) (self r3) w3 ⟨by rw [p3.1]; omega, by rw [p3.2.1]; omega, p3.2.2⟩ f4
  have p4 := reps_end (6 * N) f4 p3
  obtain ⟨a5, r5, p5⟩ := r4.av f5 p4 (av_mono (av_post hm hr) sub)
  have d0 : ∀ t < N, (H0 (nx (st t))).dep ≤ 9 := fun t ht =>
    (okH_spec (tab_ok _ (nx_lt _ (h.lt t ht))).1).d9
  have w5 := w4.keep r5 (fun t ht => by have := d0 t ht; omega)
  refine ⟨?_, fun t ht => nx_lt _ (h.lt t ht), ?_, ?_⟩
  · rw [lapT, WallMemory.foll_append, WallMemory.foll_append, WallMemory.foll_append, WallMemory.foll_append]; exact ⟨a1, a2, a3, a4, a5⟩
  · rw [Z_succ, lapW_split hm, lapT]
    simp only [List.length_append, run_add]
    exact self r5
  · rw [lapT]
    simp only [List.length_append, run_add]
    rw [show 2 * ((m + 1 : Nat) : Int) = 2 * (m : Int) + 1 + 1 by omega]; exact w5

/-! ## Flips from outside -/
/-- change the colours of the squares in `l` -/
def flip (l : List (Int × Int)) (s : State) : State :=
  { s with black := fun a b => xor (s.black a b) (l.contains (a, b)) }
theorem flip_nil (s) : flip [] s = s := by
  cases s; simp only [flip, List.contains_nil, Bool.xor_false]
/-- the three squares of slot `t`, in state `σ`, before double lap `m` -/
def three (m : Nat) (σ t : Nat) : List (Int × Int) :=
  (mv σ).map fun p => (p.1 - 5 - 24 * (t : Int), 33 + 4 * (m : Int) + p.2)
/-- the flips of all slots with `sel t = true` -/
def flips (N m : Nat) (st : Nat → Nat) (sel : Nat → Bool) : List (Int × Int) :=
  (List.range N).flatMap fun t => if sel t then three m (st t) t else []
def after (st : Nat → Nat) (sel : Nat → Bool) (t : Nat) : Nat := if sel t then mt (st t) else st t
theorem mem_flips {N m st sel a b} : (a, b) ∈ flips N m st sel ↔
    ∃ t < N, sel t = true ∧ (a + 5 + 24 * (t : Int), b - 33 - 4 * (m : Int)) ∈ mv (st t) := by
  simp only [flips, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    cases hs : sel t with
    | false => rw [hs] at h; simp at h
    | true =>
      rw [hs] at h
      obtain ⟨p, h1, h2⟩ := List.mem_map.1 h
      simp only [Prod.mk.injEq] at h2
      refine ⟨rfl, ?_⟩
      rw [show a + 5 + 24 * (t : Int) = p.1 by omega, show b - 33 - 4 * (m : Int) = p.2 by omega]; exact h1
  · rintro ⟨t, ht, hs, h⟩
    refine ⟨t, ht, ?_⟩
    rw [hs]
    refine List.mem_map.2 ⟨_, h, ?_⟩
    simp only [Prod.mk.injEq]; omega
theorem Good.flip {N r m st z'} (h : Good N r m st z') (hr' : r ≤ 24 + 4 * m) (sel : Nat → Bool)
    (hs : ∀ t < N, sel t = true → st t < 3) :
    Good N r m (after st sel) (flip (flips N m st sel) z') := by
  have hin : ∀ t < N, sel t = true → ∀ p ∈ mv (st t), inn p.1 = true ∧ -9 ≤ p.2 ∧ p.2 ≤ 0 := by
    intro t ht hs' p hp
    have := (mv_ok _ (hs t ht hs')).1
    simp only [okF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact this.1.2 p hp
  refine ⟨fun t ht => ?_, ⟨h.rl.px, h.rl.py, h.rl.pdx, h.rl.pdy, fun a b hd => ?_, fun _ _ _ => rfl⟩, fun t ht x y hx hy => ?_⟩
  · unfold after; split
    · rename_i g; exact (mv_ok _ (hs t ht g)).2
    · exact h.lt t ht
  · have : (flips N m st sel).contains (a, b) = false := by
      rw [← Bool.not_eq_true, List.contains_iff_mem, mem_flips]
      rintro ⟨t, ht, h1, h2⟩
      have := hin t ht h1 _ h2
      exact hd ⟨⟨t, ht, this.1⟩, by have := this.2; omega⟩
    show xor (z'.black a b) _ = _
    rw [this, Bool.xor_false]; exact h.rl.off a b hd
  · show xor (z'.black _ _) _ = _
    have hx' := hx
    simp only [inn, decide_eq_true_eq] at hx'
    have hc : (flips N m st sel).contains (x - 5 - 24 * (t : Int), 33 + 2 * (2 * (m : Int)) + y)
        = (sel t && (mv (st t)).contains (x, y)) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, mem_flips, Bool.and_eq_true, List.contains_iff_mem]
      constructor
      · rintro ⟨i, hi, h1, h2⟩
        have h3 := (hin i hi h1 _ h2).1
        simp only [inn, decide_eq_true_eq] at h3
        have : i = t := by omega
        subst this
        rw [show x - 5 - 24 * (i : Int) + 5 + 24 * i = x by omega,
          show 33 + 2 * (2 * (m : Int)) + y - 33 - 4 * m = y by omega] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨t, ht, h1, ?_⟩
        rw [show x - 5 - 24 * (t : Int) + 5 + 24 * t = x by omega,
          show 33 + 2 * (2 * (m : Int)) + y - 33 - 4 * m = y by omega]
        exact h2
    rw [hc]
    cases g : sel t with
    | false =>
      simp only [after, g] at hy ⊢
      rw [Bool.false_and, Bool.xor_false]; exact h.win t ht x y hx hy
    | true =>
      simp only [after, g] at hy ⊢
      simp only [ite_true] at hy ⊢
      have hok := (mv_ok _ (hs t ht g)).1
      simp only [okF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨h1, h2⟩, h3⟩ := hok
      rw [Bool.true_and, h.win t ht x y hx (by show -((H0 (st t)).dep : Int) ≤ y; omega)]
      by_cases hy4 : y < 4
      · have d9 := (okH_spec (tab_ok _ (h.lt t ht)).1).d9
        have h9 := h3 (-x - 1).toNat (List.mem_range.2 (by omega)) (y + 9).toNat (List.mem_range.2 (by omega))
        rw [show -(((-x - 1).toNat : Nat) : Int) - 1 = x by omega, show (((y + 9).toNat : Nat) : Int) - 9 = y by omega] at h9
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h9
        exact (h9.resolve_left (by omega)).symm
      · have b1 : ∀ σ < 12, (H0 σ).bits < 2 ^ 264 := by decide +kernel
        rw [c_high (b1 _ (h.lt t ht)) (by omega) (by omega), c_high (b1 _ (mv_ok _ (hs t ht g)).2) (by omega) (by omega)]
        cases hm : (mv (st t)).contains (x, y) with
        | false => rfl
        | true => have := h2 _ (List.contains_iff_mem.1 hm); omega

/-! ## The wall of the spiral is clean before the first flip -/
/-- no turn of double lap `m` is above row `c + 4 m` -/
def lowV (c : Int) (g : Seg) (e : Ev) : Bool :=
  decide ((g.uy ≤ 0 ∧ g.sy ≤ 4 ∧ e.2.1 ≤ c) ∨ (g.uy = 4 ∧ g.sy ≤ 0 ∧ e.2.1 + 4 * g.a ≤ c + 4))
def low (c : Int) (g : Seg) : Bool :=
  g.evV.all (lowV c g) && g.evW.all (fun e => decide (g.sy + g.uy ≤ 4 ∧ -4 ≤ g.sy + g.uy ∧ e.2.1 ≤ c))
theorem low_ok : segs.all (low 39) = true ∧ B10 < 2 ^ (100 * 128) := by decide +kernel
theorem low_seg {c : Int} {g : Seg} (h : low c g = true) (m : Nat) : ∀ e ∈ segE m g, e.2.1 ≤ c + 4 * m := by
  simp only [low, Bool.and_eq_true, List.all_eq_true] at h
  intro e he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨j, hj, h3⟩ := List.mem_flatMap.1 he
    obtain ⟨e', h4, rfl⟩ := List.mem_map.1 h3
    have hj := List.mem_range.1 hj
    have := h.1 e' h4
    simp only [lowV, decide_eq_true_eq] at this
    simp only [sh]
    rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have a1 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg j)
      have a2 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg m)
      omega
    · have a2 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg m)
      rw [h1]; omega
  · obtain ⟨e', h4, rfl⟩ := List.mem_map.1 he
    have := h.2 e' h4
    simp only [decide_eq_true_eq] at this
    simp only [sh]
    have a2 := Int.mul_le_mul_of_nonneg_left this.1 (Int.natCast_nonneg m)
    omega
theorem Z0_rel : Rel B10 8801 1 (Z 0) := by
  have h0 : Rel B0 8256 0 start :=
    ⟨fun a c => by rw [← pack_cells]; exact pack_spec cells (by decide +kernel) a c,
      by decide, by decide, by decide, by decide, by decide⟩
  have h10 := hop (hop (hop (hop (hop (hop (hop (hop (hop (hop h0 hop0) hop1) hop2) hop3) hop4) hop5) hop6) hop7) hop8) hop9
  simp only [← run_add] at h10
  exact h10
theorem Z_white : ∀ (m : Nat) (a b : Int), 40 + 4 * m ≤ b → (Z m).black a b = false
  | 0, a, b, h => by
    rw [Z0_rel.b, bd]
    by_cases hc : -64 ≤ a ∧ a < 64 ∧ -64 ≤ b ∧ b < 64
    · have : B10.testBit (idx a b) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le low_ok.2 (Nat.pow_le_pow_right (by omega) (by rw [idx]; omega)))
      simp [this]
    · simp [hc]
  | m + 1, a, b, h => by
    have h1 := ((good_of_foll _ _ (inv m).fol).1 a b).2
    rw [← Z_succ, evZ _ (inv m).pos, vl_none, Z_white m a b (by omega)] at h1
    · exact h1
    · intro e he hz
      obtain ⟨g, hg, h3⟩ := List.mem_flatMap.1 he
      have := low_seg (List.all_eq_true.1 low_ok.1 g hg) m e h3
      omega

/-- one clean pass, seen on the inner columns -/
theorem pass_clean {q : Nat} (h : Pat clean q q) {k r : Int} {z : State}
    (hR : ∀ a b, D q r a b → z.black a b = wall clean k (a + 5) (b - 33))
    (hp : z.x = -5 + sx k ∧ z.y = 33 + 2 * k ∧ z.dx = 0 ∧ z.dy = 1) (hw : foll (reps q) z) :
    ∀ a b, D q r a b → (run (reps q).length z).black a b = wall clean (k + 1) (a + 5) (b - 33) := by
  intro a b hd
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨d1, d2⟩ := toks_ev clean k (-5) 33 q
  rw [toks_clean] at d1 d2
  have e2 : evS (reps q) z = ev (reps q) (-5 + sx k) (33 + 2 * k) 0 1 := by rw [evS, p1, p2, p3, p4]
  rw [((good_of_foll _ _ hw).1 a b).2, e2, d2, show a - -5 = a + 5 by omega, h.inside hd.1, wall_succ, hR a b hd]
theorem av_keep {E w z x y dx dy x' y' dx' dy'} (ha : Av E w x y dx dy x' y' dx' dy') (hw : foll w z)
    (hp : z.x = x ∧ z.y = y ∧ z.dx = dx ∧ z.dy = dy) : (∀ a b, E a b → (run w.length z).black a b = z.black a b) ∧
      ((run w.length z).x = x' ∧ (run w.length z).y = y' ∧ (run w.length z).dx = dx' ∧ (run w.length z).dy = dy') := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨g1, g2⟩ := good_of_foll w z hw
  rw [finS, p1, p2, p3, p4, ha.end_] at g2
  simp only [Prod.mk.injEq] at g2
  refine ⟨fun a b hd => ?_, g2⟩
  rw [(g1 a b).2, evS, p1, p2, p3, p4, vl_none fun e he hz => ha.av e he (by rw [hz.1, hz.2]; exact hd)]; rfl
theorem clean_lap {m q : Nat} (h : Pat clean q q) (hq : q ≤ m) {r : Int} (hr : 27 ≤ r)
    (hR : ∀ a b, D q r a b → (Z m).black a b = wallAt clean m a b) :
    ∀ a b, D q r a b → (Z (m + 1)).black a b = wallAt clean (m + 1) a b := by
  have hf := (inv m).fol
  obtain ⟨q1, q2, q3, q4⟩ := (inv m).pos
  rw [lapW_split hq, WallMemory.foll_append, WallMemory.foll_append, WallMemory.foll_append, WallMemory.foll_append] at hf
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  have s0 : sx (2 * (m : Int)) = 0 := by rw [sx, odd, decide_eq_false (by omega)]; rfl
  have s1 : sx (2 * (m : Int) + 1) = 2 := by rw [sx, odd, decide_eq_true (by omega)]; rfl
  obtain ⟨b1, p1⟩ := av_keep (av_pre hq hr) f1 ⟨by rw [q1]; omega, by rw [q2]; omega, q3, q4⟩
  have b2 := pass_clean h (k := 2 * m) (r := r) (fun a b hd => (b1 a b hd).trans (hR a b hd))
    ⟨by rw [p1.1, s0]; omega, by rw [p1.2.1]; omega, p1.2.2⟩ f2
  have p2 := reps_end q f2 p1
  obtain ⟨b3, p3⟩ := av_keep (av_mid hq hr) f3 p2
  have b4 := pass_clean h (k := 2 * m + 1) (r := r) (fun a b hd => (b3 a b hd).trans (b2 a b hd))
    ⟨by rw [p3.1, s1]; omega, by rw [p3.2.1]; omega, p3.2.2⟩ f4
  have p4 := reps_end q f4 p3
  obtain ⟨b5, _⟩ := av_keep (av_post hq hr) f5 p4
  intro a b hd
  rw [Z_succ, lapW_split hq]
  simp only [List.length_append, run_add]
  rw [b5 a b hd, b4 a b hd, wallAt]; congr 1
theorem clean_wall {q m : Nat} (h2 : 2 ≤ q) (hq : q ≤ m) : ∀ (j : Nat) (a b : Int), D q (40 + 4 * m) a b →
    (Z (m + j)).black a b = wallAt clean (m + j) a b
  | 0, a, b, hd => by
    have := hd.2
    rw [Nat.add_zero, Z_white m a b hd.2, wallAt, wall_white _ _ _ _ (by omega)]
  | j + 1, a, b, hd => by
    have hP : Pat clean q q := ⟨h2, fun i hi => by simp [clean] at hi, X_clean q⟩
    exact clean_lap hP (m := m + j) (by omega) (by omega) (clean_wall h2 hq j) a b hd
/-- the clean wall is the board of state 0 -/
theorem clean_loc : ∀ i : Nat, i < 20 → ∀ j : Nat, j < 9 → par false (cat (loc false false false
      ((-(i : Int) - 1) + 4 * (((i : Int) + 1) / 4)) ((j : Int) - 9)) (((j : Int) - 9) / 2) (0 - ((j : Int) - 9) / 2).toNat)
    = (H0 0).c (-(i : Int) - 1) ((j : Int) - 9) ∨ (j : Int) - 9 < -6 := by decide +kernel
theorem clean_c (m t : Nat) {x y : Int} (hx : inn x = true) (hy : -6 ≤ y) :
    wall clean (2 * m) (x - 24 * t) (4 * m + y) = (H0 0).c x y := by
  simp only [inn, decide_eq_true_eq] at hx
  by_cases h0 : y < 0
  · have h1 := wall_loc clean (i := 6 * t + (-x) / 4) (a := x - 24 * t) m y 0
      (by rw [X_clean]; omega) (by rw [X_clean]; omega)
    have h2 := (clean_loc (-x - 1).toNat (by omega) (y + 9).toNat (by omega)).resolve_right (by omega)
    rw [show -(((-x - 1).toNat : Nat) : Int) - 1 = x by omega, show (((y + 9).toNat : Nat) : Int) - 9 = y by omega,
      show (((-x - 1).toNat : Nat) : Int) + 1 = -x by omega] at h2
    rw [Int.add_zero, X_clean, show x - 24 * (t : Int) - -4 * (6 * t + -x / 4) = x + 4 * (-x / 4) by omega] at h1
    rw [h1, ← h2]; rfl
  · rw [wall_white _ _ _ _ (by omega)]
    have : ∀ i : Nat, i < 20 → ∀ j : Nat, j < 2 → (H0 0).c (-(i : Int) - 1) (j : Int) = false := by decide +kernel
    by_cases h2 : y < 2
    · have := this (-x - 1).toNat (by omega) y.toNat (by omega)
      rw [show -(((-x - 1).toNat : Nat) : Int) - 1 = x by omega, show ((y.toNat : Nat) : Int) = y by omega] at this
      exact this.symm
    · exact (c_high (by decide +kernel) (by omega) (by omega)).symm
theorem good_start {N m : Nat} (hN : 1 ≤ N) (hm : 6 * N + 4 ≤ m) : Good N (24 + 4 * m) m (fun _ => 0) (Z m) := by
  refine ⟨fun _ _ => by decide, ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun t ht x y hx hy => ?_⟩
  have hy : -6 ≤ y := hy
  have hx' := hx
  simp only [inn, decide_eq_true_eq] at hx'
  have h := clean_wall (q := 6 * N) (m := m - 4) (by omega) (by omega) 4 (x - 5 - 24 * t) (33 + 2 * (2 * (m : Int)) + y)
    ⟨by simp only [Cols]; omega, by omega⟩
  rw [show m - 4 + 4 = m by omega] at h
  rw [h, wallAt, ← clean_c m t hx hy]; congr 1 <;> omega

/-! ## The run with flips -/
/-- first double lap at which flips are allowed, for `N` slots -/
def Q (N : Nat) : Nat := 6 * N + 4
/-- `sel j t`: slot `t` is flipped before double lap `Q N + j`.  State of slot `t` just before these flips: -/
def sts (sel : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | j + 1 => fun t => nx (after (sts sel j) (sel j) t)
/-- the turns of double lap `Q N + j` -/
def lapS (N : Nat) (sel : Nat → Nat → Bool) (j : Nat) : List Bool := lapT N (after (sts sel j) (sel j)) (Q N + j)
/-- the squares flipped before double lap `Q N + j` -/
def flS (N : Nat) (sel : Nat → Nat → Bool) (j : Nat) : List (Int × Int) := flips N (Q N + j) (sts sel j) (sel j)
/-- the state just before the flips of double lap `Q N + j` -/
def PZ (N : Nat) (sel : Nat → Nat → Bool) : Nat → State
  | 0 => Z (Q N)
  | j + 1 => run (lapS N sel j).length (flip (flS N sel j) (PZ N sel j))
/-- flips of one slot are at least three double laps apart -/
def Spaced (sel : Nat → Nat → Bool) : Prop := ∀ j t, sel j t = true → sel (j + 1) t = false ∧ sel (j + 2) t = false
/-- number of flips of slot `t` before double lap `j`, mod 2 -/
def cnt (sel : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | j + 1, t => xor (cnt sel j t) (sel j t)
/-- state, stored bit, flipped one lap ago, flipped two laps ago -/
def inv4 (σ : Nat) (c p1 p2 : Bool) : Bool :=
  if p1 then σ == 7 && !c || (σ == 4 || σ == 10) && c
  else if p2 then σ == 8 && !c || (σ == 5 || σ == 11) && c
  else (σ == 0 || σ == 2) && !c || σ == 1 && c
theorem inv4_step (σ : Nat) (hσ : σ < 12) (c p1 p2 s : Bool) (h : inv4 σ c p1 p2 = true) (hs : s = true → p1 = false ∧ p2 = false) :
    inv4 (nx (if s then mt σ else σ)) (xor c s) s p1 = true ∧ (s = true → σ < 3) := by
  have key : ∀ σ < 12, ∀ c p1 p2 s : Bool, (!inv4 σ c p1 p2 || s && (p1 || p2) ||
      inv4 (nx (if s then mt σ else σ)) (xor c s) s p1 && (!s || decide (σ < 3))) = true := by decide +kernel
  have := key σ hσ c p1 p2 s
  cases s with
  | false => simpa [h] using this
  | true => obtain ⟨rfl, rfl⟩ := hs rfl; simpa [h] using this
/-- `sel` some laps ago, `false` before the start -/
def ago (sel : Nat → Nat → Bool) (d j t : Nat) : Bool := decide (d ≤ j) && sel (j - d) t
theorem inv4_lt : ∀ σ c p1 p2, inv4 σ c p1 p2 = true → σ < 12 := by
  intro σ c p1 p2 h
  apply Classical.byContradiction; intro g
  have e : ∀ n, n < 12 → (σ == n) = false := fun n hn => by rw [beq_eq_false_iff_ne]; omega
  simp [inv4, e] at h
theorem sts_inv {sel} (hs : Spaced sel) (t : Nat) : ∀ j,
    inv4 (sts sel j t) (cnt sel j t) (ago sel 1 j t) (ago sel 2 j t) = true ∧ (sel j t = true → sts sel j t < 3)
  | 0 => ⟨rfl, fun _ => (by decide : 0 < 3)⟩
  | j + 1 => by
    have key : ∀ j, sel j t = true → ago sel 1 j t = false ∧ ago sel 2 j t = false := by
      intro j hj
      constructor
      · by_cases h : 1 ≤ j
        · cases g : sel (j - 1) t with
          | false => simp [ago, g]
          | true => have := (hs (j - 1) t g).1; rw [show j - 1 + 1 = j by omega, hj] at this; cases this
        · simp [ago, h]
      · by_cases h : 2 ≤ j
        · cases g : sel (j - 2) t with
          | false => simp [ago, g]
          | true => have := (hs (j - 2) t g).2; rw [show j - 2 + 2 = j by omega, hj] at this; cases this
        · simp [ago, h]
    have h1 := (sts_inv hs t j).1
    have h2 := (inv4_step _ (inv4_lt _ _ _ _ h1) _ _ _ (sel j t) h1 (key j)).1
    have e1 : ago sel 1 (j + 1) t = sel j t := by
      simp only [ago, Nat.add_sub_cancel]; rw [decide_eq_true (by omega), Bool.true_and]
    have e2 : ago sel 2 (j + 1) t = ago sel 1 j t := by
      simp only [ago, show j + 1 - 2 = j - 1 by omega]; congr 1
    have h3 : inv4 (sts sel (j + 1) t) (cnt sel (j + 1) t) (ago sel 1 (j + 1) t) (ago sel 2 (j + 1) t) = true := by
      rw [e1, e2]; exact h2
    exact ⟨h3, (fun h => (inv4_step _ (inv4_lt _ _ _ _ h3) _ _ _ (sel (j + 1) t) h3 (key (j + 1))).2 h)⟩

theorem PZ_good {N : Nat} (hN : 1 ≤ N) {sel} (hs : Spaced sel) : ∀ j,
    Good N (24 + 4 * (Q N : Nat)) (Q N + j) (sts sel j) (PZ N sel j) ∧
    foll (lapS N sel j) (flip (flS N sel j) (PZ N sel j))
  | 0 => by
    have hQ : 1 ≤ Q N := by rw [Q]; omega
    have h := good_start hN (m := Q N) (by rw [Q]; omega)
    have h1 := h.flip (by omega) (sel 0) (fun _ _ _ => by decide)
    exact ⟨h, (h1.lap (by rw [Q]; omega) (by omega) (by omega)).1⟩
  | j + 1 => by
    have hQ : 1 ≤ Q N := by rw [Q]; omega
    have h := (PZ_good hN hs j).1
    have h1 := h.flip (by omega) (sel j) (fun t _ => (sts_inv hs t j).2)
    have h2 := (h1.lap (by rw [Q]; omega) (by omega) (by omega)).2
    have h3 := h2.flip (by omega) (sel (j + 1)) (fun t _ => (sts_inv hs t (j + 1)).2)
    exact ⟨h2, (h3.lap (by rw [Q]; omega) (by omega) (by omega)).1⟩

/-- time from the first flips to the flips before double lap `Q N + j` -/
def tS (N : Nat) (sel : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | j + 1 => tS N sel j + (lapS N sel j).length
theorem lapT_head (N st m) : ∃ rest, lapT N st m = reps (6 + m) ++ (w70 ++ rest) := by
  refine ⟨(reps (4 + m) ++ w1) ++ (reps 2 ++ (cv (fun t => (H0 (st t)).w) N ++ (mid m (6 * N) ++
    (cv (fun t => (H1 (st t)).w) N ++ post m (6 * N))))), ?_⟩
  simp only [lapT, pre, lA, List.flatMap_cons, List.flatMap_nil, segW, List.append_assoc, List.nil_append]
theorem lapS_pos (N sel j) : 0 < (lapS N sel j).length := by
  obtain ⟨rest, h⟩ := lapT_head N (after (sts sel j) (sel j)) (Q N + j)
  rw [lapS, h, List.length_append, reps_length]; omega
theorem tS_ge (N sel) : ∀ j, j ≤ tS N sel j
  | 0 => Nat.zero_le _
  | j + 1 => by have := tS_ge N sel j; have := lapS_pos N sel j; rw [tS]; omega
theorem tS_mono (N sel) {i j : Nat} (h : i < j) : tS N sel i < tS N sel j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := lapS_pos N sel j
    rw [tS]
    by_cases g : i = j
    · subst g; omega
    · have := ih (by omega); omega
/-- the square that shows the bit of slot `t` before double lap `m` -/
def eye (m t : Nat) : Int × Int := (-17 - 24 * (t : Int), 30 + 4 * (m : Int))
theorem eye_col : ∀ σ c, inv4 σ c false false = true → 3 ≤ (H0 σ).dep ∧ (H0 σ).c (-12) (-3) = !c := by
  have key : ∀ σ < 12, ∀ c, inv4 σ c false false = true → 3 ≤ (H0 σ).dep ∧ (H0 σ).c (-12) (-3) = !c := by
    decide +kernel
  exact fun σ c h => key σ (inv4_lt _ _ _ _ h) c h
theorem read_eye {N : Nat} (hN : 1 ≤ N) {sel} (hs : Spaced sel) (j : Nat) {t : Nat} (ht : t < N)
    (h1 : ago sel 1 j t = false) (h2 : ago sel 2 j t = false) :
    (PZ N sel j).black (eye (Q N + j) t).1 (eye (Q N + j) t).2 = !cnt sel j t := by
  have h := (sts_inv hs t j).1
  rw [h1, h2] at h
  obtain ⟨e1, e2⟩ := eye_col _ _ h
  have := (PZ_good hN hs j).1.win t ht (-12) (-3) (by decide)
    (by show -((H0 (sts sel j t)).dep : Int) ≤ -3; omega)
  rw [← e2, ← this]; simp only [eye]; congr 1 <;> omega

/-! ## One round of flips -/
/-- flip the slots with `b t = true` before double lap `Q N`, and no slot later -/
def one (b : Nat → Bool) (j t : Nat) : Bool := decide (j = 0) && b t
theorem one_spaced (b) : Spaced (one b) := fun j t _ => by constructor <;> simp [one]
theorem one_cnt (b t) : ∀ j, cnt (one b) (j + 1) t = b t
  | 0 => by simp [cnt, one]
  | j + 1 => by rw [cnt, one_cnt b t j]; simp [one]
theorem flips_none (N m st) : flips N m st (fun _ => false) = [] := by simp [flips]
theorem one_run (N b) : ∀ j, PZ N (one b) (j + 1) = run (tS N (one b) (j + 1)) (flip (flS N (one b) 0) (Z (Q N)))
  | 0 => by rw [PZ, tS, tS, Nat.zero_add]; rfl
  | j + 1 => by
    have : flS N (one b) (j + 1) = [] := by
      rw [flS, show one b (j + 1) = fun _ => false by funext t; simp [one]]; exact flips_none _ _ _
    rw [PZ, this, flip_nil, one_run N b j, ← run_add]; rfl
theorem one_foll {N : Nat} (hN : 1 ≤ N) (b j) :
    foll (lapS N (one b) j) (run (tS N (one b) j) (flip (flS N (one b) 0) (Z (Q N)))) := by
  have h := (PZ_good hN (one_spaced b) j).2
  cases j with
  | zero => exact h
  | succ j =>
    have : flS N (one b) (j + 1) = [] := by
      rw [flS, show one b (j + 1) = fun _ => false by funext t; simp [one]]; exact flips_none _ _ _
    rw [this, flip_nil, one_run] at h; exact h
/-- the colour under the ant after `n` steps, which is also its turn (white: right, black: left) -/
def turnOf (s : State) (n : Nat) : Bool := (run n s).black (run n s).x (run n s).y
theorem one_turn {N : Nat} (hN : 1 ≤ N) (b j) (i : Nat) (hi : i < (lapS N (one b) j).length) :
    turnOf (flip (flS N (one b) 0) (Z (Q N))) (tS N (one b) j + i) = (lapS N (one b) j)[i] := by
  rw [turnOf, run_add]; exact Langton.foll_get _ _ (one_foll hN b j) i hi
theorem one_never {N : Nat} (hN : 1 ≤ N) (b) (P : Nat) (hP : 0 < P) :
    ¬ ∃ M, ∀ t, M ≤ t → turnOf (flip (flS N (one b) 0) (Z (Q N))) (t + P) = turnOf (flip (flS N (one b) 0) (Z (Q N))) t := by
  apply not_periodic _ P hP
  intro M
  obtain ⟨rest, hr⟩ := lapT_head N (after (sts (one b) M) (one b M)) (Q N + M)
  refine ⟨tS N (one b) M, 6 + (Q N + M), rest, tS_ge _ _ _, by omega, ?_⟩
  rw [← hr]; exact fun i hi => one_turn hN b M i hi

/-- the step of the 12-square spiral at which the flips are made, for `N` slots -/
def writeTime (N : Nat) : Nat := tm (6 * N + 4)
/-- the three squares of slot `t` (of `N`) at that step -/
def cells3 (N t : Nat) : List (Int × Int) :=
  [(-14 - 24 * (t : Int), 45 + 24 * (N : Int)), (-14 - 24 * (t : Int), 47 + 24 * (N : Int)),
   (-17 - 24 * (t : Int), 48 + 24 * (N : Int))]
/-- the squares to flip for the bits `b` -/
def pattern (N : Nat) (b : Nat → Bool) : List (Int × Int) :=
  (List.range N).flatMap fun t => if b t then cells3 N t else []
theorem pattern_eq (N b) : flS N (one b) 0 = pattern N b := by
  rw [flS, flips, pattern]
  apply flatMap_congr'
  intro t _
  have : one b 0 t = b t := by simp [one]
  rw [this]
  cases b t with
  | false => rfl
  | true =>
    simp only [ite_true, three, cells3, sts, mv, List.getD_cons_zero, List.map_cons, List.map_nil, Q, List.cons.injEq,
      Prod.mk.injEq, and_true]
    omega
theorem read_one {N : Nat} (hN : 1 ≤ N) (b : Nat → Bool) (j t : Nat) (ht : t < N) :
    (run (tS N (one b) (j + 3)) (flip (pattern N b) (run (writeTime N) start))).black
      (-17 - 24 * (t : Int)) (58 + 24 * (N : Int) + 4 * (j : Int)) = !b t := by
  have h := read_eye hN (one_spaced b) (j + 3) ht (by simp [ago, one]) (by simp [ago, one])
  rw [one_cnt, one_run, pattern_eq] at h
  rw [← h]; simp only [eye, Q]; congr 1; omega

/-- **Writing during the run.**  Take the run of the 12-square spiral, and `N ≥ 1`.  At the fixed step
`writeTime N` flip, for every set bit `t < N` of ANY string `b`, the three squares `cells3 N t`, all at once.  Then
the ant never becomes periodic (no highway of any period), and at each later lap time `τ j`, for ever,
the square `(-17 - 24 t, 58 + 24 N + 4 j)` is white exactly if bit `t` is 1.  (The times `τ j` depend on `b`.) -/
theorem write_once (N : Nat) (hN : 1 ≤ N) (b : Nat → Bool) :
    let s := flip (pattern N b) (run (writeTime N) start)
    (∀ P, 0 < P → ¬ ∃ M, ∀ t, M ≤ t → turnOf s (t + P) = turnOf s t) ∧
    ∃ τ : Nat → Nat, (∀ j, τ j < τ (j + 1)) ∧
      ∀ j t, t < N → (run (τ j) s).black (-17 - 24 * (t : Int)) (58 + 24 * (N : Int) + 4 * (j : Int)) = !b t := by
  refine ⟨fun P hP => ?_, fun j => tS N (one b) (j + 3), fun j => tS_mono _ _ (by omega), read_one hN b⟩
  have := one_never hN b P hP
  rw [pattern_eq] at this; exact this

/-- state of a slot with bit `c`, `j` double laps after the flips -/
def stg : Nat → Bool → Nat
  | 0, c => if c then 3 else 0
  | j + 1, c => nx (stg j c)
theorem one_after (b : Nat → Bool) (t : Nat) : ∀ j, after (sts (one b) j) (one b j) t = stg j (b t)
  | 0 => by simp only [after, sts, one, stg, mt]; simp
  | j + 1 => by
    have h : one b (j + 1) t = false := by simp [one]
    rw [after, h]; exact congrArg nx (one_after b t j)
theorem stg_late (c : Bool) : ∀ j, stg (j + 3) c = if c then 1 else 0
  | 0 => by cases c <;> rfl
  | j + 1 => by rw [show j + 1 + 3 = j + 3 + 1 by omega, stg, stg_late c j]; cases c <;> rfl
/-! ## What is written behind the ant is never changed again -/
/-- turns of a double lap at a square of an inner column of slot `t` -/
theorem lapT_vl {N : Nat} {st : Nat → Nat} (hst : ∀ t < N, st t < 12) {m : Nat} (hm : 6 * N ≤ m) {t : Nat} (ht : t < N)
    {x b : Int} (hx : inn x = true) (hb : 27 ≤ b) (h0 : vs 0 (H0 (st t)) x (b - 33 - 4 * m) = [])
    (h1 : vs 2 (H1 (st t)) x (b - 35 - 4 * m) = []) :
    vl (ev (lapT N st m) (33 + 4 * m) 4 1 0) (x - 5 - 24 * t) b = [] := by
  have k0 : ∀ t < N, OkH 0 (H0 (st t)) (H1 (st t)) := fun t ht => okH_spec (tab_ok _ (hst t ht)).1
  have k1 : ∀ t < N, OkH 2 (H1 (st t)) (H0 (nx (st t))) := fun t ht => okH_spec (tab_ok _ (hst t ht)).2
  have hd : D (6 * N) b (x - 5 - 24 * t) b := DS_sub (N := N)
    ⟨⟨t, ht, by rw [show x - 5 - 24 * (t : Int) + 5 + 24 * t = x by omega]; exact hx⟩, Int.le_refl _⟩
  have av : ∀ {w X Y dx dy X' Y' dx' dy'}, Av (D (6 * N) b) w X Y dx dy X' Y' dx' dy' →
      vl (ev w X Y dx dy) (x - 5 - 24 * t) b = [] := fun h =>
    vl_none fun e he hz => h.av e he (by rw [hz.1, hz.2]; exact hd)
  simp only [inn, decide_eq_true_eq] at hx
  have mid0 : ∀ {s : Int} {H H' : Nat → Half} (y0 : Int), (∀ t < N, OkH s (H t) (H' t)) → vs s (H t) x (b - y0) = [] →
      fin (cv (fun t => (H t).w) N) (-5 + s) y0 0 1 = (-5 - 24 * N + s, y0, 0, 1) ∧
      vl (ev (cv (fun t => (H t).w) N) (-5 + s) y0 0 1) (x - 5 - 24 * t) b = [] := by
    intro s H H' y0 hk hv
    obtain ⟨c1, c2⟩ := cv_ev (w := fun t => (H t).w) (s := s) (-5) y0 N fun t ht => (hk t ht).en
    refine ⟨c1, ?_⟩
    rw [c2, cv_one ht]
    · rw [← hv, vs]; congr 1; omega
    · intro i hi hne
      exact Classical.byContradiction fun g => by have := (hk i hi).bd _ _ g; omega
  obtain ⟨a1, a2⟩ := mid0 (33 + 4 * m) k0 (by rw [show b - (33 + 4 * (m : Int)) = b - 33 - 4 * m by omega]; exact h0)
  obtain ⟨b1, b2⟩ := mid0 (35 + 4 * m) k1 (by rw [show b - (35 + 4 * (m : Int)) = b - 35 - 4 * m by omega]; exact h1)
  rw [show (-5 : Int) + 0 = -5 by omega] at a1 a2
  rw [show (-5 : Int) - 24 * (N : Int) + 0 = -5 - 4 * (6 * N : Nat) by omega] at a1
  rw [show (-5 : Int) + 2 = -3 by omega] at b1 b2
  rw [show (-5 : Int) - 24 * (N : Int) + 2 = -3 - 4 * (6 * N : Nat) by omega] at b1
  rw [lapT, ev_append, vl_append, av (av_pre hm hb), (av_pre hm hb).end_, ev_append, vl_append]
  simp only
  rw [a2, a1, ev_append, vl_append]
  simp only
  rw [av (av_mid hm hb), (av_mid hm hb).end_, ev_append, vl_append]
  simp only
  rw [b2, b1, av (av_post hm hb)]; rfl
/-- in the settled states 0 and 1 this square shows the bit and is not visited any more -/
theorem ink : ∀ c : Bool, let σ := if c then 1 else 0
    vs 0 (H0 σ) (-11) (-5) = [] ∧ (H0 σ).c (-11) (-5) = c ∧ 5 ≤ (H0 σ).dep ∧
      (H0 σ).dep ≤ 6 ∧ (H1 σ).dep ≤ 6 := by decide +kernel
theorem one_state (b : Nat → Bool) (t j : Nat) : sts (one b) (j + 3) t = if b t then 1 else 0 := by
  have h := one_after b t (j + 3)
  have : one b (j + 3) t = false := by simp [one]
  rw [after, this] at h
  rw [← stg_late (b t) j, ← h]; rfl
theorem frozen {N : Nat} (hN : 1 ≤ N) (b : Nat → Bool) (j t : Nat) (ht : t < N) : ∀ k n : Nat,
    tS N (one b) (j + 3) ≤ n → n ≤ tS N (one b) (j + 3 + k) →
    (run n (flip (flS N (one b) 0) (Z (Q N)))).black (-16 - 24 * (t : Int)) (56 + 24 * (N : Int) + 4 * (j : Int)) = b t
  | 0, n, h1, h2 => by
    have hn : n = tS N (one b) (j + 2 + 1) := Nat.le_antisymm h2 h1
    have := (PZ_good hN (one_spaced b) (j + 3)).1.win t ht (-11) (-5) (by decide)
      (by show -((H0 (sts (one b) (j + 3) t)).dep : Int) ≤ -5; rw [one_state]; have := (ink (b t)).2.2.1; omega)
    simp only [one_state] at this
    rw [(ink (b t)).2.1, show j + 3 = j + 2 + 1 from rfl, one_run, ← hn] at this
    rw [← this]; congr 1 <;> simp only [Q] <;> omega
  | k + 1, n, h1, h2 => by
    by_cases g : n ≤ tS N (one b) (j + 3 + k)
    · exact frozen hN b j t ht k n h1 g
    · have ih := frozen hN b j t ht k (tS N (one b) (j + 3 + k)) (by
        by_cases k0 : k = 0
        · subst k0; exact Nat.le_refl _
        · exact Nat.le_of_lt (tS_mono _ _ (by omega))) (Nat.le_refl _)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le g)
      have hd : d ≤ (lapS N (one b) (j + 3 + k)).length := by
        have : tS N (one b) (j + 3 + (k + 1)) = tS N (one b) (j + 3 + k) + (lapS N (one b) (j + 3 + k)).length := rfl
        omega
      rw [run_add, untouched _ _ d _ _ (one_foll hN b (j + 3 + k)) hd ?_]
      · exact ih
      · have hP := (PZ_good hN (one_spaced b) (j + 3 + k)).1.rl
        rw [show j + 3 + k = j + 2 + k + 1 by omega, one_run, show j + 2 + k + 1 = j + 3 + k by omega] at hP
        obtain ⟨q1, q2, q3, q4⟩ := (inv (Q N + (j + 3 + k))).pos
        rw [evS, hP.px, hP.py, hP.pdx, hP.pdy, q1, q2, q3, q4, show (33 : Int) + ((Q N + (j + 3 + k) : Nat) : Int) * 4 =
          33 + 4 * ((Q N + (j + 3 + k) : Nat) : Int) by omega, show (4 : Int) + ((Q N + (j + 3 + k) : Nat) : Int) * 0 = 4 by omega,
          show (-16 : Int) - 24 * (t : Int) = -11 - 5 - 24 * t by omega]
        have hs : after (sts (one b) (j + 3 + k)) (one b (j + 3 + k)) t = if b t then 1 else 0 := by
          rw [one_after, show j + 3 + k = j + k + 3 by omega, stg_late]
        obtain ⟨i1, _, _, i5, i6⟩ := ink (b t)
        have o := tab_ok (if b t then 1 else 0) (by split <;> decide)
        refine lapT_vl (fun t _ => ?_) (by simp only [Q]; omega) ht (by decide) (by omega) ?_ ?_
        · rw [one_after, show j + 3 + k = j + k + 3 by omega, stg_late]; split <;> decide
        · rw [hs]
          by_cases k0 : k = 0
          · subst k0; rw [← i1]; congr 1; simp only [Q]; omega
          · exact Classical.byContradiction fun g => by
              have := (okH_spec o.1).bd _ _ g; simp only [Q] at this; omega
        · rw [hs]
          exact Classical.byContradiction fun g => by
            have := (okH_spec o.2).bd _ _ g; simp only [Q] at this; omega
/-- a bound for the lap times that does not depend on the bits -/
def bound (N : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => bound N j + ((pre (Q N + j)).length + (N * 276 + ((mid (Q N + j) (6 * N)).length +
      (N * 276 + (post (Q N + j) (6 * N)).length))))
theorem w276 : ∀ σ < 12, (H0 σ).w.length ≤ 276 ∧ (H1 σ).w.length ≤ 276 := by decide +kernel
theorem cv_le {f : Nat → List Bool} : ∀ n, (∀ t < n, (f t).length ≤ 276) → (cv f n).length ≤ n * 276
  | 0, _ => by simp [cv]
  | n + 1, h => by
    have := cv_le n fun t ht => h t (by omega); have := h n (by omega)
    rw [cv, List.length_append, Nat.succ_mul]; omega
theorem bound_ok {N : Nat} (b) : ∀ j, tS N (one b) j ≤ bound N j
  | 0 => Nat.le_refl _
  | j + 1 => by
    have h : ∀ t < N, after (sts (one b) j) (one b j) t < 12 := by
      intro t _
      rw [one_after]
      have : ∀ j c, stg j c < 12 := by
        intro j c; induction j with
        | zero => cases c <;> decide
        | succ j ih => exact nx_lt _ ih
      exact this _ _
    have h0 := cv_le (f := fun t => (H0 (after (sts (one b) j) (one b j) t)).w) N fun t ht => (w276 _ (h t ht)).1
    have h1 := cv_le (f := fun t => (H1 (after (sts (one b) j) (one b j) t)).w) N fun t ht => (w276 _ (h t ht)).2
    have := bound_ok (N := N) b j
    rw [tS, bound, lapS, lapT]
    simp only [List.length_append]; omega
/-- **Writing during the run, three flips for each set bit, reading times that depend only on `N`.**
For every `N ≥ 1` there are a step `W` of the run of the 12-square spiral, three squares `p t` for each `t` and times `T j` such
that for EVERY string `b` of `N` bits: flip at step `W` the squares `p t` of the set bits, and nothing else, ever.
Then all rows from `56 + 24 N` on are still white, the turns never become periodic (no highway of any period), and for every `j` the square `(-16 - 24 t, 56 + 24 N + 4 j)`
is black exactly if bit `t` is 1, at every time from `T j` on.  So each later double lap `j` writes a new copy of the string. -/
theorem write_sparse (N : Nat) (hN : 1 ≤ N) :
    ∃ (W : Nat) (p : Nat → List (Int × Int)) (T : Nat → Nat), (∀ t, (p t).length = 3) ∧
      ∀ b : Nat → Bool,
        let s := flip ((List.range N).flatMap fun t => if b t then p t else []) (run W start)
        (∀ x y, 56 + 24 * (N : Int) ≤ y → s.black x y = false) ∧
        (∀ P, 0 < P → ¬ ∃ M, ∀ t, M ≤ t → turnOf s (t + P) = turnOf s t) ∧
        ∀ j t n, t < N → T j ≤ n →
          (run n s).black (-16 - 24 * (t : Int)) (56 + 24 * (N : Int) + 4 * (j : Int)) = b t := by
  refine ⟨writeTime N, cells3 N, fun j => bound N (j + 3), fun _ => rfl, fun b => ⟨fun x y hy => ?_, fun P hP => ?_, fun j t n ht hn => ?_⟩⟩
  · have hc : (pattern N b).contains (x, y) = false := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
      intro h
      obtain ⟨t, _, h⟩ := List.mem_flatMap.1 h
      split at h
      · simp only [cells3, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h; omega
      · cases h
    have hz : (run (writeTime N) start).black x y = false := Z_white (6 * N + 4) x y (by omega)
    show xor ((run (writeTime N) start).black x y) ((pattern N b).contains (x, y)) = false
    rw [hz, hc]; rfl
  · have := one_never hN b P hP
    rw [pattern_eq] at this; exact this
  · have h := frozen hN b j t ht n n (Nat.le_trans (bound_ok b _) hn)
      (Nat.le_trans (by omega) (tS_ge N (one b) (j + 3 + n)))
    rw [pattern_eq] at h; exact h

/-! ## Two slots for a bit: all times depend on the number of bits only -/
/-- slots `2t`, `2t + 1` hold bit `t` and its opposite -/
def dual (b : Nat → Bool) (i : Nat) : Bool := if i % 2 = 0 then b (i / 2) else !b (i / 2)
theorem dual0 (b t) : dual b (2 * t) = b t := by rw [dual, ite_eq_left (by omega)]; congr 1; omega
theorem dual1 (b t) : dual b (2 * t + 1) = !b t := by rw [dual, ite_eq_right (by omega)]; congr 2; omega
theorem cv_len_dual (g : Bool → List Bool) (b : Nat → Bool) : ∀ n,
    (cv (fun i => g (dual b i)) (2 * n)).length = n * ((g true).length + (g false).length)
  | 0 => by simp [cv]
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, cv, cv, List.length_append, List.length_append, cv_len_dual g b n,
      dual0, dual1, Nat.succ_mul]
    cases b n <;> simp only [Bool.not_true, Bool.not_false] <;> omega
def ln (h : Nat → Half) (j : Nat) : Nat := (h (stg j true)).w.length + (h (stg j false)).w.length
/-- length of double lap `j` after the flips, for `N` bits -/
def lapLenD (N j : Nat) : Nat :=
  (pre (Q (2 * N) + j)).length + (N * ln H0 j + ((mid (Q (2 * N) + j) (6 * (2 * N))).length +
    (N * ln H1 j + (post (Q (2 * N) + j) (6 * (2 * N))).length)))
theorem lapS_len (N b j) : (lapS (2 * N) (one (dual b)) j).length = lapLenD N j := by
  have h : ∀ h : Nat → Half, (cv (fun t => (h (after (sts (one (dual b)) j) (one (dual b) j) t)).w) (2 * N)).length = N * ln h j := by
    intro h
    rw [ln, ← cv_len_dual (fun c => (h (stg j c)).w) b N, cv_congr fun t _ => by rw [one_after]]
  simp only [lapS, lapT, List.length_append, h, lapLenD]
def timeD (N : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => timeD N j + lapLenD N j
theorem tS_dual (N b) : ∀ j, tS (2 * N) (one (dual b)) j = timeD N j
  | 0 => rfl
  | j + 1 => by rw [tS, tS_dual N b j, lapS_len, timeD]
theorem cv_split (f : Nat → List Bool) (i : Nat) : ∀ n, i < n → ∃ rest, cv f n = cv f i ++ (f i ++ rest)
  | n + 1, h => by
    by_cases g : i = n
    · subst g; exact ⟨[], by simp [cv]⟩
    · obtain ⟨rest, hr⟩ := cv_split f i n (by omega)
      exact ⟨rest ++ f n, by rw [cv, hr]; simp only [List.append_assoc]⟩
/-- the time at which the turn of the ant shows bit `t`, in double lap `j + 3` after the flips -/
def readD (N j t : Nat) : Nat := timeD N (j + 3) + ((pre (Q (2 * N) + (j + 3))).length + (t * ln H0 (j + 3) + 82))
theorem w82 : ∀ c : Bool, 82 < (H0 (if c then 1 else 0)).w.length ∧ (H0 (if c then 1 else 0)).w[82]? = some (!c) := by
  decide +kernel
theorem turn_dual {N : Nat} (hN : 1 ≤ N) (b : Nat → Bool) (j t : Nat) (ht : t < N) :
    turnOf (flip (pattern (2 * N) (dual b)) (run (writeTime (2 * N)) start)) (readD N j t) = !b t ∧
    readD N j t < timeD N (j + 4) := by
  obtain ⟨rest, h⟩ := cv_split (fun i => (H0 (after (sts (one (dual b)) (j + 3)) (one (dual b) (j + 3)) i)).w) (2 * t) (2 * N) (by omega)
  have hl : (cv (fun i => (H0 (after (sts (one (dual b)) (j + 3)) (one (dual b) (j + 3)) i)).w) (2 * t)).length = t * ln H0 (j + 3) := by
    rw [ln, ← cv_len_dual (fun c => (H0 (stg (j + 3) c)).w) b t, cv_congr fun t _ => by rw [one_after]]
  simp only [one_after _ (2 * t), dual0, stg_late] at h
  obtain ⟨w1, w2⟩ := w82 (b t)
  have hs : lapS (2 * N) (one (dual b)) (j + 3) = (pre (Q (2 * N) + (j + 3)) ++
      cv (fun i => (H0 (after (sts (one (dual b)) (j + 3)) (one (dual b) (j + 3)) i)).w) (2 * t)) ++
      ((H0 (if b t then 1 else 0)).w ++ (rest ++ (mid (Q (2 * N) + (j + 3)) (6 * (2 * N)) ++
        (cv (fun i => (H1 (after (sts (one (dual b)) (j + 3)) (one (dual b) (j + 3)) i)).w) (2 * N) ++
          post (Q (2 * N) + (j + 3)) (6 * (2 * N)))))) := by
    rw [lapS, lapT, h]; simp only [List.append_assoc]
  have hi : (pre (Q (2 * N) + (j + 3))).length + (t * ln H0 (j + 3) + 82) < (lapS (2 * N) (one (dual b)) (j + 3)).length := by
    rw [hs, List.length_append, List.length_append, List.length_append, hl]; omega
  constructor
  · have h1 := one_turn (by omega) (dual b) (j + 3) _ hi
    rw [tS_dual, pattern_eq] at h1
    refine h1.trans ?_
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi, hs, List.getElem?_append_right (by rw [List.length_append, hl]; omega),
      List.length_append, hl, show (pre (Q (2 * N) + (j + 3))).length + (t * ln H0 (j + 3) + 82)
        - ((pre (Q (2 * N) + (j + 3))).length + t * ln H0 (j + 3)) = 82 by omega, List.getElem?_append_left w1, w2]
  · rw [lapS_len] at hi
    show _ < timeD N (j + 3) + lapLenD N (j + 3)
    rw [readD]; omega

/-- **Writing during the run, with times that depend only on `N`.**  For every `N ≥ 1` there are
a step `W` of the run of the 12-square spiral, three squares `p t c` for every bit number `t` and value `c`, and times
`T j`, `U j t`, such that for EVERY string `b` of `N` bits: flip at step `W` the `3 N` squares `p t (b t)`, `t < N`,
and nothing else, ever.  Then
1. the turns of the ant never become periodic, for any period: no highway;
2. at every time `T j` after the flips the square `(-17 - 48 t, 58 + 48 N + 4 j)` is white exactly if bit `t` is 1;
3. at every time `U j t`, between `T j` and `T (j + 1)`, the ant turns right exactly if bit `t` is 1. -/
theorem write_balanced (N : Nat) (hN : 1 ≤ N) :
    ∃ (W : Nat) (p : Nat → Bool → List (Int × Int)) (T : Nat → Nat) (U : Nat → Nat → Nat),
      (∀ t c, (p t c).length = 3) ∧ (∀ j, T j < T (j + 1)) ∧ (∀ j t, t < N → T j ≤ U j t ∧ U j t < T (j + 1)) ∧
      ∀ b : Nat → Bool,
        let s := flip ((List.range N).flatMap fun t => p t (b t)) (run W start)
        (∀ P, 0 < P → ¬ ∃ M, ∀ t, M ≤ t → turnOf s (t + P) = turnOf s t) ∧
        (∀ j t, t < N → (run (T j) s).black (-17 - 48 * (t : Int)) (58 + 48 * (N : Int) + 4 * (j : Int)) = !b t) ∧
        (∀ j t, t < N → turnOf s (U j t) = !b t) := by
  refine ⟨writeTime (2 * N), fun t c => cells3 (2 * N) (if c then 2 * t else 2 * t + 1), fun j => timeD N (j + 3), readD N,
    fun _ _ => rfl, fun j => ?_, fun j t ht => ?_, fun b => ?_⟩
  · simp only [← tS_dual N (fun _ => false)]; exact tS_mono _ _ (by omega)
  · exact ⟨Nat.le_add_right _ _, (turn_dual hN (fun _ => false) j t ht).2⟩
  · have hp : ((List.range N).flatMap fun t => cells3 (2 * N) (if b t then 2 * t else 2 * t + 1)) = pattern (2 * N) (dual b) := by
      have : ∀ M n, ((List.range n).flatMap fun t => cells3 M (if b t then 2 * t else 2 * t + 1))
          = (List.range (2 * n)).flatMap fun i => if dual b i then cells3 M i else [] := by
        intro M n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ, List.range_succ,
            List.flatMap_append, List.flatMap_append, List.flatMap_append, ih, List.append_assoc]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dual0, dual1]
          cases b n <;> simp
      exact this _ _
    simp only [hp]
    refine ⟨fun P hP => ?_, fun j t ht => ?_, fun j t ht => (turn_dual hN b j t ht).1⟩
    · have := one_never (N := 2 * N) (by omega) (dual b) P hP
      rw [pattern_eq] at this; exact this
    · have := read_one (N := 2 * N) (by omega) (dual b) j (2 * t) (by omega)
      rw [tS_dual, dual0] at this
      rw [← this]; congr 1 <;> omega

/-! ## Writing again and again -/
/-- the run with flips from outside: `f n` is the list of squares whose colours are changed just before step `n` -/
def drive (f : Nat → List (Int × Int)) : Nat → State
  | 0 => start
  | n + 1 => step (flip (f n) (drive f n))
theorem drive_run {f : Nat → List (Int × Int)} {n : Nat} {l} (h0 : f n = l) : ∀ d,
    (∀ i, 1 ≤ i → i ≤ d → f (n + i) = []) → drive f (n + (d + 1)) = run (d + 1) (flip l (drive f n))
  | 0, _ => by rw [← h0]; rfl
  | d + 1, h => by
    rw [show n + (d + 1 + 1) = n + (d + 1) + 1 by omega, drive, h (d + 1) (by omega) (by omega), flip_nil,
      drive_run h0 d (fun i h1 h2 => h i h1 (by omega)), show d + 1 + 1 = (d + 1) + 1 from rfl, run_add (d + 1) 1]; rfl
theorem drive_plain {f : Nat → List (Int × Int)} : ∀ n, (∀ i < n, f i = []) → drive f n = run n start
  | 0, _ => rfl
  | n + 1, h => by rw [drive, h n (by omega), flip_nil, drive_plain n fun i hi => h i (by omega), run_add n 1]; rfl
/-- the step before which the flips of double lap `Q N + j` are made -/
def tau (N : Nat) (sel : Nat → Nat → Bool) (j : Nat) : Nat := writeTime N + tS N sel j
open Classical in
/-- all flips -/
noncomputable def allF (N : Nat) (sel : Nat → Nat → Bool) (n : Nat) : List (Int × Int) :=
  if h : ∃ j, n = tau N sel j then flS N sel (Classical.choose h) else []
theorem tau_inj {N sel i j} (h : tau N sel i = tau N sel j) : i = j := by
  simp only [tau] at h
  rcases Nat.lt_trichotomy i j with g | g | g
  · have := tS_mono N sel g; omega
  · exact g
  · have := tS_mono N sel g; omega
theorem allF_at (N sel j) : allF N sel (tau N sel j) = flS N sel j := by
  have h : ∃ i, tau N sel j = tau N sel i := ⟨j, rfl⟩
  rw [allF, dite_eq_left h, ← tau_inj (Classical.choose_spec h)]
theorem allF_off {N sel n} (h : ∀ j, n ≠ tau N sel j) : allF N sel n = [] := by
  rw [allF, dite_eq_right fun ⟨j, hj⟩ => h j hj]
theorem drive_PZ (N sel) : ∀ j, drive (allF N sel) (tau N sel j) = PZ N sel j
  | 0 => by
    rw [drive_plain _ fun i hi => allF_off fun j hj => by simp only [tau, tS] at hi hj; omega]; rfl
  | j + 1 => by
    have h1 := lapS_pos N sel j
    obtain ⟨d, hd⟩ : ∃ d, (lapS N sel j).length = d + 1 := ⟨(lapS N sel j).length - 1, by omega⟩
    have h2 := drive_run (allF_at N sel j) d fun i g1 g2 => allF_off fun k hk => by
      simp only [tau] at hk
      by_cases g : k ≤ j
      · by_cases g' : k = j
        · subst g'; omega
        · have := tS_mono N sel (show k < j by omega); omega
      · have : tS N sel (j + 1) ≤ tS N sel k := by
          by_cases g' : k = j + 1
          · rw [g']; exact Nat.le_refl _
          · exact Nat.le_of_lt (tS_mono N sel (by omega))
        rw [tS] at this; omega
    rw [PZ, ← drive_PZ N sel j, hd, ← h2, tau, tS, hd, tau]; congr 1; omega
def count (p : Nat → Bool) (N : Nat) : Nat := ((List.range N).filter p).length
theorem flS_len {N : Nat} {sel} (hs : Spaced sel) (j) : (flS N sel j).length = 3 * count (sel j) N := by
  rw [flS, flips, count]
  have hm : ∀ σ < 3, (mv σ).length = 3 := by decide
  generalize List.range N = l
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.filter_cons]
    cases h : sel j t with
    | false => simp
    | true => simp [three, hm _ ((sts_inv hs t j).2 h)]; omega
theorem flS_mem {N : Nat} {sel} (hs : Spaced sel) (j) : ∀ p ∈ flS N sel j,
    ∃ t < N, sel j t = true ∧ -22 - 24 * (t : Int) ≤ p.1 ∧ p.1 ≤ -14 - 24 * (t : Int) := by
  rintro ⟨a, b⟩ hp
  obtain ⟨t, ht, h1, h2⟩ := mem_flips.1 hp
  have : ∀ σ < 3, ∀ p ∈ mv σ, -17 ≤ p.1 ∧ p.1 ≤ -9 := by decide
  have := this _ ((sts_inv hs t j).2 h1) _ h2
  exact ⟨t, ht, h1, by simp only at *; omega⟩

/-- **Each slot is a switch.**  Take the run of the 12-square spiral, `N ≥ 1` slots, and ANY plan `sel` that uses
a slot at most once in three double laps (`sel j t`: use slot `t` before double lap `j`).  Then there are flips `f` such that
1. squares are changed at the lap times `τ j` only, three squares for each slot used, inside that slot;
2. at every lap time `τ j`, the square `eye` of every slot `t` that was not used in the last two laps is white exactly
   if slot `t` was used an odd number of times before.
So three flips write a bit, and three other flips clear it, as often as we like, in every slot independently. -/
theorem toggle_tape (N : Nat) (hN : 1 ≤ N) (sel : Nat → Nat → Bool)
    (hs : ∀ j t, sel j t = true → sel (j + 1) t = false ∧ sel (j + 2) t = false) :
    ∃ (f : Nat → List (Int × Int)) (τ : Nat → Nat),
      τ 0 = writeTime N ∧ (∀ j, τ j < τ (j + 1)) ∧ (∀ n, (∀ j, n ≠ τ j) → f n = []) ∧
      (∀ j, (f (τ j)).length = 3 * count (sel j) N) ∧
      (∀ j, ∀ p ∈ f (τ j), ∃ t < N, sel j t = true ∧ -22 - 24 * (t : Int) ≤ p.1 ∧ p.1 ≤ -14 - 24 * (t : Int)) ∧
      ∀ j t, t < N → (∀ i, i < j → j ≤ i + 2 → sel i t = false) →
        (drive f (τ j)).black (-17 - 24 * (t : Int)) (46 + 24 * (N : Int) + 4 * (j : Int)) = !cnt sel j t := by
  refine ⟨allF N sel, tau N sel, rfl, fun j => ?_, fun n h => allF_off h, fun j => ?_, fun j => ?_, fun j t ht h => ?_⟩
  · have := tS_mono N sel (show j < j + 1 by omega); simp only [tau]; omega
  · rw [allF_at]; exact flS_len hs j
  · rw [allF_at]; exact flS_mem hs j
  · have ha : ∀ d, 1 ≤ d → d ≤ 2 → ago sel d j t = false := by
      intro d h1 h2
      by_cases g : d ≤ j
      · rw [ago, h (j - d) (by omega) (by omega), Bool.and_false]
      · simp [ago, g]
    have := read_eye hN hs j ht (ha 1 (by omega) (by omega)) (ha 2 (by omega) (by omega))
    rw [drive_PZ, ← this]; simp only [eye, Q]; congr 1; omega

/-- plan that writes the strings `u 0`, `u 1`, ... one after the other, one string in three double laps -/
def plan (u : Nat → Nat → Bool) (j t : Nat) : Bool :=
  decide (j % 3 = 0) && xor (u (j / 3) t) (decide (1 ≤ j / 3) && u (j / 3 - 1) t)
theorem plan_cnt (u t) : ∀ i, cnt (plan u) (3 * i + 3) t = u i t
  | 0 => by simp [cnt, plan]
  | i + 1 => by
    rw [show 3 * (i + 1) + 3 = 3 * i + 3 + 1 + 1 + 1 by omega, cnt, cnt, cnt, plan_cnt u t i]
    have e0 : plan u (3 * i + 3) t = xor (u (i + 1) t) (u i t) := by
      rw [plan, decide_eq_true (by omega), show (3 * i + 3) / 3 = i + 1 by omega, decide_eq_true (by omega), Nat.add_sub_cancel]; simp
    have e1 : plan u (3 * i + 3 + 1) t = false := by rw [plan, decide_eq_false (by omega)]; rfl
    have e2 : plan u (3 * i + 3 + 1 + 1) t = false := by rw [plan, decide_eq_false (by omega)]; rfl
    rw [e0, e1, e2]; cases u i t <;> cases u (i + 1) t <;> rfl
/-- **A rewritable memory.**  For every `N ≥ 1` and EVERY endless sequence `u 0, u 1, ...` of strings of `N` bits there are
flips `f` in the run of the 12-square spiral, at the times `σ 0 < σ 1 < ...` only, three for each bit that changes
(before `u 0` all bits are 0), such that just before the flips for `u (i + 1)` the wall shows exactly the string `u i`. -/
theorem rewritable (N : Nat) (hN : 1 ≤ N) (u : Nat → Nat → Bool) :
    ∃ (f : Nat → List (Int × Int)) (σ : Nat → Nat),
      σ 0 = writeTime N ∧ (∀ i, σ i < σ (i + 1)) ∧ (∀ n, (∀ i, n ≠ σ i) → f n = []) ∧
      (f (σ 0)).length = 3 * count (u 0) N ∧
      (∀ i, (f (σ (i + 1))).length = 3 * count (fun t => xor (u (i + 1) t) (u i t)) N) ∧
      ∀ i t, t < N → (drive f (σ (i + 1))).black (-17 - 24 * (t : Int)) (58 + 24 * (N : Int) + 12 * (i : Int)) = !u i t := by
  have off : ∀ j t, j % 3 ≠ 0 → plan u j t = false := fun j t h => by rw [plan, decide_eq_false h]; rfl
  have on : ∀ j t, plan u j t = true → j % 3 = 0 := fun j t h =>
    Classical.byContradiction fun g => by rw [off j t g] at h; cases h
  obtain ⟨f, τ, h0, h1, h2, h3, _, h4⟩ := toggle_tape N hN (plan u)
    (fun j t h => by have := on j t h; exact ⟨off _ _ (by omega), off _ _ (by omega)⟩)
  refine ⟨f, fun i => τ (3 * i), h0, fun i => ?_, fun n hn => ?_, ?_, fun i => ?_, fun i t ht => ?_⟩
  · have a := h1 (3 * i); have b := h1 (3 * i + 1); have c := h1 (3 * i + 2)
    exact Nat.lt_trans a (Nat.lt_trans b c)
  · by_cases g : ∃ j, n = τ j
    · obtain ⟨j, rfl⟩ := g
      have hj : j % 3 ≠ 0 := fun h => hn (j / 3) (by show τ j = τ (3 * (j / 3)); rw [show 3 * (j / 3) = j by omega])
      have := h3 j
      rw [count, List.filter_eq_nil_iff.2 (fun t _ => by simp [off j t hj])] at this
      exact List.eq_nil_of_length_eq_zero this
    · exact h2 n fun j hj => g ⟨j, hj⟩
  · refine (h3 0).trans ?_
    congr 2; funext t; simp [plan]
  · refine (h3 (3 * (i + 1))).trans ?_
    congr 2; funext t
    rw [plan, decide_eq_true (by omega), show 3 * (i + 1) / 3 = i + 1 by omega, decide_eq_true (by omega), Nat.add_sub_cancel]; simp
  · have := h4 (3 * i + 3) t ht fun k h5 h6 => off k t (by omega)
    rw [plan_cnt] at this
    rw [← this]; show (drive f (τ (3 * i + 3))).black _ _ = _; congr 1; omega

/-- the settled slots: `V V V V V V`, `V J J V V` and `V J V J V`, with the joint words `J0` (even) and `J1` (odd) -/
theorem settled_words :
    (H0 0).w = reps 6 ∧ (H1 0).w = reps 6 ∧
    (H0 1).w = V ++ J0 ++ J0 ++ V ++ V ∧ (H1 1).w = V ++ J1 ++ J1 ++ V ++ V ∧
    (H0 2).w = V ++ J0 ++ V ++ J0 ++ V ∧ (H1 2).w = V ++ J1 ++ V ++ J1 ++ V := by decide +kernel

end WallWrite
