import LShapedSpiralBase
/-
Lengthening a verified run of the ant.

A finite run is cut along vertical and horizontal lines. Where the path crosses such a line it is a
repeated word (`up`, `down`), everything else lies clearly on one side (`below`, `above`). Then `k` further periods
can be inserted at the line: the ant follows the longer path on the correspondingly longer board.
Core library only, no `native_decide`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace JointChain
open Langton

/-! ## One coordinate -/
/-- undo the insertion of `k` periods `p` at the line `c` -/
def g (c p : Int) (k : Nat) (y : Int) : Int :=
  if y < c then y else if y < c + k * p then c - p + (y - c) % p else y - k * p

inductive Cl where | below | above | up | down
  deriving DecidableEq
def Cl.cross : Cl → Bool | .up => true | .down => true | _ => false
/-- does a piece begin (end) above the line? -/
def Cl.fi : Cl → Bool | .above => true | .down => true | _ => false
def Cl.fo : Cl → Bool | .above => true | .up => true | _ => false

/-- copies `j < N` of a piece begin at `s + j * u` and stay within `lo .. hi` of their beginning -/
def Is (c p : Int) : Cl → Int → Int → Nat → Int → Int → Prop
  | .below, s, u, N, _, hi => ∀ j : Nat, j < N → s + j * u + hi < c - p
  | .above, s, u, N, lo, _ => ∀ j : Nat, j < N → c ≤ s + j * u + lo
  | .up, s, u, N, lo, hi => u = p ∧ s + hi < c ∧ c ≤ s + lo + N * p
  | .down, s, u, N, lo, hi => u = -p ∧ c - p ≤ s + lo ∧ s + hi - N * p < c - p

def iS (p : Int) (k : Nat) (cl : Cl) (s : Int) : Int := if cl.fi then s + k * p else s
def iN (k : Nat) (cl : Cl) (N : Nat) : Nat := if cl.cross then N + k else N

def P3 (p : Int) : Prop := p = 4 ∨ p = 8 ∨ p = 64

theorem oneD {c p : Int} (hp : P3 p) (k : Nat) {cl : Cl} {s u : Int} {N : Nat} {lo hi : Int}
    (h : Is c p cl s u N lo hi) (y : Int) : ∃ d : Nat, d + N ≤ iN k cl N ∧ ∀ o, lo ≤ o → o ≤ hi →
      (∀ j : Nat, j < N → (iS p k cl s + ((j + d : Nat) : Int) * u + o = y ↔ s + j * u + o = g c p k y)) ∧
      ∀ j : Nat, j < iN k cl N → (j < d ∨ d + N ≤ j) → iS p k cl s + j * u + o ≠ y := by
  cases cl with
  | below =>
    refine ⟨0, by simp [iN, Cl.cross], fun o h1 h2 => ⟨fun j hj => ?_, fun j hj h' => ?_⟩⟩
    · have := h j hj
      simp only [iS, Cl.fi, Nat.add_zero, g, ite_true, Bool.false_eq_true, ite_false]
      rcases hp with rfl | rfl | rfl <;> (repeat' split) <;> first | omega | contradiction
    · simp only [iN, Cl.cross] at hj; simp at hj; omega
  | above =>
    refine ⟨0, by simp [iN, Cl.cross], fun o h1 h2 => ⟨fun j hj => ?_, fun j hj h' => ?_⟩⟩
    · have := h j hj
      simp only [iS, Cl.fi, Nat.add_zero, g, ite_true, Bool.false_eq_true, ite_false]
      rcases hp with rfl | rfl | rfl <;> (repeat' split) <;> first | omega | contradiction
    · simp only [iN, Cl.cross] at hj; simp at hj; omega
  | up =>
    obtain ⟨rfl, h1, h2⟩ := h
    refine ⟨if y < c then 0 else if y < c + k * u then ((y - c) / u + 1).toNat else k, ?_, fun o ho ho' => ?_⟩
    · simp only [iN, Cl.cross, ite_true]
      rcases hp with rfl | rfl | rfl <;> (repeat' split) <;> omega
    · simp only [iS, Cl.fi, g, iN, Cl.cross, ite_true, Bool.false_eq_true, ite_false]
      rcases hp with rfl | rfl | rfl <;> (repeat' split) <;> refine ⟨fun j hj => ?_, fun j hj h' => ?_⟩ <;> omega
  | down =>
    obtain ⟨rfl, h1, h2⟩ := h
    refine ⟨if y < c then k else if y < c + k * p then k - ((y - c) / p + 1).toNat else 0, ?_, fun o ho ho' => ?_⟩
    · simp only [iN, Cl.cross, ite_true]
      rcases hp with rfl | rfl | rfl <;> (repeat' split) <;> omega
    · simp only [iS, Cl.fi, g, iN, Cl.cross, ite_true]
      rcases hp with rfl | rfl | rfl <;> (repeat' split) <;> refine ⟨fun j hj => ?_, fun j hj h' => ?_⟩ <;> omega

/-- a higher line on the same axis does not disturb a lower one -/
theorem Is.higher {c p c' p' : Int} (hp : P3 p) (hp' : P3 p') {cl cl' : Cl} {s u : Int} {N : Nat} {lo hi : Int} (k : Nat)
    (hl : lo ≤ hi) (hN : 1 ≤ N) (h : Is c p cl s u N lo hi) (h' : Is c' p' cl' s u N lo hi) (hc : c ≤ c' - p')
    (hx : cl.cross = true → cl' = .below) : Is c p cl (iS p' k cl' s) u (iN k cl' N) lo hi := by
  cases cl' with
  | below => exact h
  | above =>
    cases cl with
    | below => have a := h 0 hN; have b := h' 0 hN; rcases hp with rfl | rfl | rfl <;> rcases hp' with rfl | rfl | rfl <;> omega
    | above =>
      intro j hj; have a := h j hj
      simp only [iS, Cl.fi, ite_true]; rcases hp' with rfl | rfl | rfl <;> omega
    | up => cases hx rfl
    | down => cases hx rfl
  | up =>
    obtain ⟨rfl, h1, h2⟩ := h'
    cases cl with
    | below =>
      have a := h (N - 1) (by omega)
      rcases hp with rfl | rfl | rfl <;> rcases hp' with rfl | rfl | rfl <;> omega
    | above =>
      intro j hj; have a := h 0 hN
      simp only [iS, Cl.fi, Bool.false_eq_true, ite_false]; rcases hp' with rfl | rfl | rfl <;> omega
    | up => cases hx rfl
    | down => cases hx rfl
  | down =>
    obtain ⟨rfl, h1, h2⟩ := h'
    cases cl with
    | below => have a := h 0 hN; rcases hp with rfl | rfl | rfl <;> rcases hp' with rfl | rfl | rfl <;> omega
    | above =>
      intro j hj; have a := h (N - 1) (by omega)
      simp only [iN, Cl.cross, ite_true] at hj
      simp only [iS, Cl.fi, ite_true]; rcases hp' with rfl | rfl | rfl <;> omega
    | up => cases hx rfl
    | down => cases hx rfl

/-- repeating a piece in the other direction does not disturb this coordinate -/
theorem Is.perp {c p : Int} (hp : P3 p) {cl : Cl} {s u : Int} {N N' : Nat} {lo hi : Int} (hN : 1 ≤ N)
    (h : Is c p cl s u N lo hi) (hu : N' = N ∨ u = 0) : Is c p cl s u N' lo hi := by
  rcases hu with rfl | rfl
  · exact h
  · cases cl with
    | below => intro j _; have := h 0 hN; omega
    | above => intro j _; have := h 0 hN; omega
    | up => have := h.1; rcases hp with rfl | rfl | rfl <;> omega
    | down => have := h.1; rcases hp with rfl | rfl | rfl <;> omega

/-! ## Pieces of a path -/
/-- a word with its beginning heading, its displacement, its end heading and its extent -/
structure Wd where
  w : List Bool
  dx : Int
  dy : Int
  ux : Int
  uy : Int
  ex : Int
  ey : Int
  xl : Int
  xh : Int
  yl : Int
  yh : Int
def Wd.ok (W : Wd) : Bool :=
  fin W.w 0 0 W.dx W.dy == (W.ux, W.uy, W.ex, W.ey) &&
  (ev W.w 0 0 W.dx W.dy).all (fun e => decide (W.xl ≤ e.1 ∧ e.1 ≤ W.xh ∧ W.yl ≤ e.2.1 ∧ e.2.1 ≤ W.yh)) &&
  decide (W.xl ≤ W.xh ∧ W.yl ≤ W.yh)

/-- `N` copies of a word, the first one at `(x, y)`, with the position relative to the five lines -/
structure It where
  W : Wd
  x : Int
  y : Int
  N : Nat
  a1 : Cl
  a2 : Cl
  b1 : Cl
  b2 : Cl
  b3 : Cl
def rep (w : List Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => w ++ rep w n
def It.word (i : It) : List Bool := rep i.W.w i.N
def It.E (i : It) : List Ev := (List.range i.N).flatMap fun j : Nat =>
  (ev i.W.w 0 0 i.W.dx i.W.dy).map (sh (i.x + j * i.W.ux) (i.y + j * i.W.uy))

theorem rep_ev {w : List Bool} {ux uy hx hy : Int} (h : fin w 0 0 hx hy = (ux, uy, hx, hy)) (n : Nat) : ∀ x y,
    ev (rep w n) x y hx hy = (List.range n).flatMap (fun j : Nat => (ev w 0 0 hx hy).map (sh (x + j * ux) (y + j * uy)))
    ∧ fin (rep w n) x y hx hy = (x + n * ux, y + n * uy, hx, hy) := by
  have hw : ∀ x y, fin w x y hx hy = (x + ux, y + uy, hx, hy) := by
    intro x y
    have := fin_shift w 0 0 hx hy x y
    simp only [Int.zero_add, h] at this
    rw [this, Int.add_comm x, Int.add_comm y]
  have hv : ∀ x y, ev w x y hx hy = (ev w 0 0 hx hy).map (sh x y) := by
    intro x y; have := ev_shift w 0 0 hx hy x y; simpa only [Int.zero_add] using this
  induction n with
  | zero => intro x y; simp [rep, ev, fin]
  | succ n ih =>
    intro x y
    have h1 := ih (x + ux) (y + uy)
    constructor
    · rw [rep, ev_append, hw, List.range_succ_eq_map, List.flatMap_cons, h1.1, List.flatMap_map, hv]
      congr 1
      · simp
      · congr 1; funext j
        rw [show x + ux + (j : Int) * ux = x + ((Nat.succ j : Nat) : Int) * ux by
            rw [Nat.succ_eq_add_one, Int.natCast_add, Int.add_mul]; omega,
          show y + uy + (j : Int) * uy = y + ((Nat.succ j : Nat) : Int) * uy by
            rw [Nat.succ_eq_add_one, Int.natCast_add, Int.add_mul]; omega]
    · rw [rep, fin_append, hw, h1.2]
      simp only [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      congr 1
      · omega
      · congr 1; omega

/-- position and heading -/
abbrev Q := Int × Int × Int × Int
/-- the pieces fit together, from `q` to `e` -/
def Chained : List It → Q → Q → Prop
  | [], q, e => q = e
  | i :: l, q, e => q = (i.x, i.y, i.W.dx, i.W.dy) ∧ (i.N = 1 ∨ (i.W.ex = i.W.dx ∧ i.W.ey = i.W.dy)) ∧
      Chained l (i.x + i.N * i.W.ux, i.y + i.N * i.W.uy, i.W.ex, i.W.ey) e
def words (l : List It) : List Bool := l.flatMap It.word
def evs (l : List It) : List Ev := l.flatMap It.E

theorem chained_ev : ∀ (l : List It) (q e : Q), (∀ i ∈ l, i.W.ok = true) → Chained l q e →
    ev (words l) q.1 q.2.1 q.2.2.1 q.2.2.2 = evs l ∧ fin (words l) q.1 q.2.1 q.2.2.1 q.2.2.2 = e
  | [], q, e, _, h => by cases h; exact ⟨rfl, rfl⟩
  | i :: l, q, e, hW, h => by
    obtain ⟨rfl, hN, h⟩ := h
    have hw := hW i (List.mem_cons_self ..)
    simp only [Wd.ok, Bool.and_eq_true, beq_iff_eq] at hw
    have hw := hw.1.1
    have key : ev i.word i.x i.y i.W.dx i.W.dy = i.E ∧
        fin i.word i.x i.y i.W.dx i.W.dy = (i.x + i.N * i.W.ux, i.y + i.N * i.W.uy, i.W.ex, i.W.ey) := by
      rcases hN with hN | ⟨h1, h2⟩
      · simp only [It.word, It.E, hN, rep, List.append_nil]
        have a := ev_shift i.W.w 0 0 i.W.dx i.W.dy i.x i.y
        have b := fin_shift i.W.w 0 0 i.W.dx i.W.dy i.x i.y
        simp only [Int.zero_add, hw] at a b
        constructor
        · rw [a]; simp
        · rw [b]; simp [Int.add_comm]
      · rw [h1, h2] at hw ⊢
        exact rep_ev hw i.N i.x i.y
    have ih := chained_ev l _ e (fun j hj => hW j (List.mem_cons_of_mem _ hj)) h
    simp only [words, evs, List.flatMap_cons] at ih ⊢
    rw [ev_append, fin_append, key.1, key.2, ih.1]
    exact ⟨rfl, ih.2⟩

/-! ## Inserting periods into a path -/
def insY (p : Int) (k : Nat) (sel : It → Cl) (i : It) : It :=
  { i with y := iS p k (sel i) i.y, N := iN k (sel i) i.N }
def insX (p : Int) (k : Nat) (sel : It → Cl) (i : It) : It :=
  { i with x := iS p k (sel i) i.x, N := iN k (sel i) i.N }
def IsY (c p : Int) (sel : It → Cl) (i : It) : Prop :=
  Is c p (sel i) i.y i.W.uy i.N i.W.yl i.W.yh ∧ ((sel i).cross = true → i.W.ux = 0 ∧ i.W.ex = i.W.dx ∧ i.W.ey = i.W.dy)
def IsX (c p : Int) (sel : It → Cl) (i : It) : Prop :=
  Is c p (sel i) i.x i.W.ux i.N i.W.xl i.W.xh ∧ ((sel i).cross = true → i.W.uy = 0 ∧ i.W.ex = i.W.dx ∧ i.W.ey = i.W.dy)

theorem flat_shift {β} (f f' : Nat → List β) {d N N' : Nat} (h : d + N ≤ N') (h1 : ∀ j, j < N → f' (j + d) = f j)
    (h2 : ∀ j, j < N' → (j < d ∨ d + N ≤ j) → f' j = []) : (List.range N').flatMap f' = (List.range N).flatMap f := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.range_add, List.flatMap_append, List.flatMap_append, List.flatMap_map, List.flatMap_map]
  have a : (List.range d).flatMap f' = [] := by
    rw [List.flatMap_eq_nil_iff]; intro j hj; rw [List.mem_range] at hj; exact h2 j (by omega) (.inl hj)
  have b : (List.range r).flatMap (fun j => f' (d + N + j)) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro j hj; rw [List.mem_range] at hj; exact h2 _ (by omega) (.inr (by omega))
  rw [a, b, List.nil_append, List.append_nil]
  apply flatMap_congr'
  intro j hj; rw [List.mem_range] at hj; rw [Nat.add_comm d j]; exact h1 j hj

theorem Wd.bounds {W : Wd} (h : W.ok = true) : ∀ e ∈ ev W.w 0 0 W.dx W.dy,
    W.xl ≤ e.1 ∧ e.1 ≤ W.xh ∧ W.yl ≤ e.2.1 ∧ e.2.1 ≤ W.yh := by
  simp only [Wd.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.2
theorem Wd.le {W : Wd} (h : W.ok = true) : W.xl ≤ W.xh ∧ W.yl ≤ W.yh := by
  simp only [Wd.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem vl_insY {c p : Int} (hp : P3 p) (k : Nat) (sel : It → Cl) {i : It} (hW : i.W.ok = true) (h : IsY c p sel i)
    (a b : Int) : vl (insY p k sel i).E a b = vl i.E a (g c p k b) := by
  obtain ⟨d, hd, h1⟩ := oneD hp k h.1 b
  simp only [It.E, insY, vl_flatMap]
  have hx : ∀ j : Nat, ((j + d : Nat) : Int) * i.W.ux = j * i.W.ux := by
    intro j
    cases hc : (sel i).cross
    · simp only [iN, hc] at hd
      have : d = 0 := by simp at hd; omega
      rw [this, Nat.add_zero]
    · rw [(h.2 hc).1]; simp
  apply flat_shift _ _ hd
  · intro j hj
    apply vl_congr
    intro e he
    have hb := Wd.bounds hW e he
    have := (h1 e.2.1 hb.2.2.1 hb.2.2.2).1 j hj
    rw [hx]
    constructor
    · rintro ⟨q1, q2⟩; exact ⟨q1, by have := this.1 (by omega); omega⟩
    · rintro ⟨q1, q2⟩; exact ⟨q1, by have := this.2 (by omega); omega⟩
  · intro j hj h'
    apply vl_nil
    rintro e he ⟨-, q⟩
    have hb := Wd.bounds hW e he
    exact (h1 e.2.1 hb.2.2.1 hb.2.2.2).2 j hj h' (by omega)

theorem vl_insX {c p : Int} (hp : P3 p) (k : Nat) (sel : It → Cl) {i : It} (hW : i.W.ok = true) (h : IsX c p sel i)
    (a b : Int) : vl (insX p k sel i).E a b = vl i.E (g c p k a) b := by
  obtain ⟨d, hd, h1⟩ := oneD hp k h.1 a
  simp only [It.E, insX, vl_flatMap]
  have hx : ∀ j : Nat, ((j + d : Nat) : Int) * i.W.uy = j * i.W.uy := by
    intro j
    cases hc : (sel i).cross
    · simp only [iN, hc] at hd
      have : d = 0 := by simp at hd; omega
      rw [this, Nat.add_zero]
    · rw [(h.2 hc).1]; simp
  apply flat_shift _ _ hd
  · intro j hj
    apply vl_congr
    intro e he
    have hb := Wd.bounds hW e he
    have := (h1 e.1 hb.1 hb.2.1).1 j hj
    rw [hx]
    constructor
    · rintro ⟨q1, q2⟩; exact ⟨by have := this.1 (by omega); omega, q2⟩
    · rintro ⟨q1, q2⟩; exact ⟨by have := this.2 (by omega); omega, q2⟩
  · intro j hj h'
    apply vl_nil
    rintro e he ⟨q, -⟩
    have hb := Wd.bounds hW e he
    exact (h1 e.1 hb.1 hb.2.1).2 j hj h' (by omega)

theorem q4 {x y x' y' : Int} {z : Int × Int} (h : x = x') (h' : y = y') : (x, y, z) = (x', y', z) := by rw [h, h']

/-- the path begins above the line iff `f`, ends above it iff `f'`, and neighbours agree -/
def Flags (sel : It → Cl) : List It → Bool → Bool → Prop
  | [], f, f' => f = f'
  | i :: l, f, f' => f = (sel i).fi ∧ Flags sel l (sel i).fo f'
def up (f : Bool) (p : Int) (k : Nat) : Int := if f then k * p else 0

theorem chained_insY {c p : Int} (hp : P3 p) (k : Nat) (sel : It → Cl) : ∀ (l : List It) (q e : Q) (f f' : Bool),
    (∀ i ∈ l, IsY c p sel i) → Chained l q e → Flags sel l f f' →
    Chained (l.map (insY p k sel)) (q.1, q.2.1 + up f p k, q.2.2) (e.1, e.2.1 + up f' p k, e.2.2)
  | [], q, e, f, f', _, h, hf => by cases h; cases hf; rfl
  | i :: l, q, e, f, f', hi, h, hf => by
    obtain ⟨rfl, hN, h⟩ := h
    obtain ⟨rfl, hf⟩ := hf
    have h0 := hi i (List.mem_cons_self ..)
    have ih := chained_insY hp k sel l _ e _ f' (fun j hj => hi j (List.mem_cons_of_mem _ hj)) h hf
    simp only [List.map_cons, Chained]
    refine ⟨?_, ?_, ?_⟩
    · simp only [insY, iS, up]; cases (sel i).fi <;> simp
    · cases hc : (sel i).cross
      · simp only [insY, iN, hc]; simpa using hN
      · exact .inr (h0.2 hc).2
    · refine cast (congrArg (fun z => Chained (l.map (insY p k sel)) z _) ?_) ih
      apply q4
      all_goals simp only [insY, iS, iN, up]
      all_goals
        obtain ⟨h1, h2⟩ := h0
        cases hs : sel i <;> simp only [hs, Cl.fi, Cl.fo, Cl.cross, ite_true, ite_false, Bool.false_eq_true, Is, true_implies, false_implies] at h1 h2 ⊢
        all_goals first
          | omega
          | (rw [h2.1]; simp; done)
          | (rw [h1.1]; rcases hp with rfl | rfl | rfl <;> omega)

theorem chained_insX {c p : Int} (hp : P3 p) (k : Nat) (sel : It → Cl) : ∀ (l : List It) (q e : Q) (f f' : Bool),
    (∀ i ∈ l, IsX c p sel i) → Chained l q e → Flags sel l f f' →
    Chained (l.map (insX p k sel)) (q.1 + up f p k, q.2) (e.1 + up f' p k, e.2)
  | [], q, e, f, f', _, h, hf => by cases h; cases hf; rfl
  | i :: l, q, e, f, f', hi, h, hf => by
    obtain ⟨rfl, hN, h⟩ := h
    obtain ⟨rfl, hf⟩ := hf
    have h0 := hi i (List.mem_cons_self ..)
    have ih := chained_insX hp k sel l _ e _ f' (fun j hj => hi j (List.mem_cons_of_mem _ hj)) h hf
    simp only [List.map_cons, Chained]
    refine ⟨?_, ?_, ?_⟩
    · simp only [insX, iS, up]; cases (sel i).fi <;> simp
    · cases hc : (sel i).cross
      · simp only [insX, iN, hc]; simpa using hN
      · exact .inr (h0.2 hc).2
    · refine cast (congrArg (fun z => Chained (l.map (insX p k sel)) z _) ?_) ih
      apply q4
      all_goals simp only [insX, iS, iN, up]
      all_goals
        obtain ⟨h1, h2⟩ := h0
        cases hs : sel i <;> simp only [hs, Cl.fi, Cl.fo, Cl.cross, ite_true, ite_false, Bool.false_eq_true, Is, true_implies, false_implies] at h1 h2 ⊢
        all_goals first
          | omega
          | (rw [h2.1]; simp; done)
          | (rw [h1.1]; rcases hp with rfl | rfl | rfl <;> omega)

end JointChain
