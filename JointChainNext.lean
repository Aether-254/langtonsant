import JointChainCompare
/-
The board after a block of laps is a board of the next family. See `JointChainRun`.

Every step from one block to the next is one finite comparison (`strip`, checked by the kernel in `JointChainCompare`) and
the identities below for the inserted periods.
Core library only, no `native_decide`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace JointChain
open Langton

/-! ## Finite comparisons -/
theorem cmp_spec {D N D' N' hp} {ly : Int → Int} {F' K0 s} (h : ∀ i, i < 16 → cmp D N D' N' hp ly F' K0 s i = true)
    (o1 : ∀ a, ¬ (-248 ≤ a ∧ a < 168) → ¬ (-184 ≤ GX F' K0 (a + s) ∧ GX F' K0 (a + s) < 104))
    (o2 : ∀ b, ¬ (-208 ≤ b ∧ b < 464) → ¬ (-144 ≤ ly b ∧ ly b < 336) ∧ ¬ (-144 ≤ GY F' K0 (b + s) ∧ GY F' K0 (b + s) < 336))
    (a b : Int) : cell D N D' N' hp a (ly b) (GX F' K0 (a + s)) (GY F' K0 (b + s)) a b = true :=
  strip_spec (rx := fun a => GX F' K0 (a + s)) (ry := fun b => GY F' K0 (b + s))
    h o1 o2 a b

/-- the marked squares of `D` are marked in `M` -/
theorem sub_mask {D M : Nat} (h : Nat.beq (Nat.land D M) D = true) (a b : Int) (hm : bd M a b = false) : bd D a b = false := by
  have h := Nat.eq_of_beq_eq_true h
  rw [Bool.eq_false_iff]
  intro hd
  rw [bd, Bool.and_eq_true] at hd
  have h2 := hd.2
  rw [← h, show Nat.land D M = D &&& M from rfl, Nat.testBit_and, Bool.and_eq_true] at h2
  rw [bd, hd.1, h2.2] at hm; cases hm

/-! ## Identities for one line -/
/-- insert `m` more periods and move by `n ≤ m` of them -/
theorem g_move {c p : Int} (hp : P3 p) (k : Nat) {m n : Nat} (h : n ≤ m) (y : Int) :
    g c p (k + m) (y + n * p) = g c p m (g c p k y + n * p) := by
  unfold g; rcases hp with rfl | rfl | rfl <;> (repeat' split) <;> omega
theorem g_add {c p : Int} (hp : P3 p) (k m : Nat) (y : Int) : g c p (k + m) y = g c p m (g c p k y) := by
  have := g_move (c := c) hp k (Nat.zero_le m) y; simpa using this
theorem g_shift (c p : Int) (k : Nat) (y s : Int) : g c p k (y - s) = g (c + s) p k y - s := by
  unfold g
  rw [show c + s + k * p = c + k * p + s by omega, show y - s - c = y - (c + s) by omega]
  (repeat' split) <;> omega
theorem g_zero (c p y : Int) : g c p 0 y = y := by unfold g; (repeat' split) <;> omega
theorem g_low {c p y : Int} (k : Nat) (h : y < c) : g c p k y = y := by unfold g; rw [ite_eq_left h]

/-! ## The columns -/
theorem hX {F F' : Fam} (h : Std F) (h' : Std F') {K K' K0 : Par} {n m : Nat} {s : Int} (hs : s = n * 4) (hs' : s = m * 8)
    (h1 : K'.a1 = K.a1 + n) (h2 : K'.a2 = K.a2 + m) (h3 : K0.a1 = n) (h4 : K0.a2 = m) (a : Int) :
    ∃ δ, GX F K a = δ ∧ GX F' K' (a + s) = GX F' K0 (δ + s) ∧ (67 ≤ δ ∨ 67 ≤ a - sX K → a - sX K = δ) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [GX, h.x1, h.x2, h'.x1, h'.x2, h1, h2, h3, h4]
    rw [hs, g_move p4 K.a1 (Nat.le_refl n)]
    generalize g (-77) 4 K.a1 a = z
    have b1 : ∀ w : Int, -77 ≤ w → g (-77) 4 n (w + n * 4) = w ∨ (w < -77 + 0 ∧ False) := by
      intro w hw; left; unfold g; (repeat' split) <;> omega
    by_cases hz : z < -77
    · have e : g (-77) 4 n (z + n * 4) < -77 := by unfold g; (repeat' split) <;> omega
      rw [g_low (y := z) K.a2 (by omega), g_low (c := -30) (K.a2 + m) (by omega), g_low (c := -30) m (by omega)]
    · have e : -77 ≤ g (-30) 8 K.a2 z := by unfold g; (repeat' split) <;> omega
      rw [(b1 z (by omega)).resolve_right (by simp), (b1 _ e).resolve_right (by simp), g_add p8]
  · simp only [GX, sX, h.x1, h.x2]
    generalize K.a1 = p; generalize K.a2 = q
    unfold g; (repeat' split) <;> omega

/-! ## The rows

`w = g (-28) 4 b1 b` is the row with the first line removed. -/
theorem low1 (n : Nat) {z s : Int} (hs : s = 2 * n) (n4 : 4 ∣ s) (hz : z < s - 28) : g (-28) 4 n (z + s) < -28 := by
  unfold g; (repeat' split) <;> omega
theorem high1 (n : Nat) {z s : Int} (hs : s = 2 * n) (hz : s - 28 ≤ z) : g (-28) 4 n (z + s) = z - s := by
  unfold g; (repeat' split) <;> omega
theorem move1 (k n : Nat) {r : Nat} {s : Int} (hs : s = r * 4) (hr : r ≤ n) (b : Int) :
    g (-28) 4 (k + n) (b + s) = g (-28) 4 n (g (-28) 4 k b + s) := by
  rw [hs]; exact g_move p4 k hr b
theorem mid1 (k : Nat) (b : Int) : (-28 ≤ g (-28) 4 k b → g (-28) 4 k b = b - k * 4) ∧ (76 ≤ b - k * 4 → g (-28) 4 k b = b - k * 4) ∨
    (-32 ≤ g (-28) 4 k b ∧ g (-28) 4 k b < -28 ∧ b - k * 4 < -28) := by
  unfold g; (repeat' split) <;> omega

theorem g_ge {c p : Int} (hp : P3 p) (k : Nat) {y l : Int} (h : l ≤ y) (hl : l ≤ c - p) : l ≤ g c p k y := by
  unfold g; rcases hp with rfl | rfl | rfl <;> (repeat' split) <;> omega
theorem g_lt {c p : Int} (hp : P3 p) (k : Nat) {y l : Int} (h : y < l) (hl : l ≤ c) : g c p k y < l := by
  rw [g_low k (by omega)]; exact h
theorem g_eq {c p : Int} (hp : P3 p) (k : Nat) {y : Int} (h : g c p k y < c - p) : g c p k y = y := by
  unfold g at h ⊢; rcases hp with rfl | rfl | rfl <;> (repeat' split at h) <;> (repeat' split) <;> omega

/-- the pair `y2`, `y3` for `n ≤ 2`: one line `c`, the other is idle -/
theorem GY_one {F : Fam} (h1 : F.y1 = -28) (h2 : F.p2 = 4) {K : Par} (h3 : K.b3 = 0) (b : Int) :
    GY F K b = g F.y2 4 K.b2 (g (-28) 4 K.b1 b) := by rw [GY, h3, g_zero, h1, h2]

theorem w_eq {k : Nat} {b δ w : Int} (e : w = g (-28) 4 k b) (h1 : -28 ≤ δ → w ≤ 115 ∨ 115 < δ) (h2 : w ≤ 115 → δ = w) (h3 : 115 < w → 115 < δ) :
    (76 ≤ δ ∧ δ ≤ 115) ∨ (76 ≤ b - k * 4 ∧ b - k * 4 ≤ 115) → b - k * 4 = δ := by
  have := mid1 k b
  rw [← e] at this
  intro h; omega

/-- three or more pairs, one more is eaten: `3 + (j + 1) → 3 + j` -/
theorem hY33 {F : Fam} (hF : F = P3.F) {K K' : Par} {j c : Nat} (h1 : K'.b1 = K.b1 + 32) (h2 : K.b2 = j + 1) (h2' : K'.b2 = j)
    (h3 : K'.b3 = K.b3 + 16) (b : Int) :
    ∃ δ, GY F K b = g 137 64 1 δ ∧ GY F K' (b + 64) = GY F KA (δ + 64) ∧ (true = true →
      (76 ≤ δ ∧ δ ≤ 115) ∨ (76 ≤ b - sY K ∧ b - sY K ≤ 115) → b - sY K = δ) := by
  subst hF
  simp only [GY, P3.F, KA, h1, h2, h2', h3, sY]
  rw [move1 K.b1 32 (r := 16) (by omega) (by omega)]
  generalize hw : g (-28) 4 K.b1 b = w
  refine ⟨g 284 4 K.b3 (g 201 64 j w), ?_, ?_, ?_⟩
  · have e1 : g 137 64 (j + 1) w = g 137 64 1 (g 201 64 j w) := by unfold g; (repeat' split) <;> omega
    rw [e1]
    generalize g 201 64 j w = v
    unfold g; (repeat' split) <;> omega
  · by_cases hz : w < 36
    · rw [g_low (c := 201) j (by omega), g_low (c := 284) K.b3 (by omega)]
      have := low1 32 (s := 64) (by omega) (by omega) (show w < 64 - 28 by omega)
      rw [g_low (c := 137) j (by omega), g_zero, g_low (c := 220) _ (by omega), g_low (c := 220) _ (by omega)]
    · have hv : 36 ≤ g 201 64 j w := g_ge (.inr (.inr rfl)) j (by omega) (by omega)
      have hu : 36 ≤ g 284 4 K.b3 (g 201 64 j w) := g_ge p4 _ hv (by omega)
      rw [high1 32 (by omega) (by omega), high1 32 (by omega) (by omega), g_zero, g_shift, g_shift, g_shift]
      rw [show (220 : Int) + 64 = 284 from rfl, show (137 : Int) + 64 = 201 from rfl, g_add p4]
  · intro _
    refine w_eq hw.symm ?_ ?_ ?_
    · intro _; by_cases h : w ≤ 115
      · exact .inl h
      · right; have := g_ge (c := 201) (p := 64) (.inr (.inr rfl)) j (y := w) (l := 116) (by omega) (by omega)
        have := g_ge (c := 284) p4 K.b3 this (by omega); omega
    · intro h; rw [g_low (c := 201) j (by omega), g_low _ (by omega)]
    · intro h; have := g_ge (c := 201) (p := 64) (.inr (.inr rfl)) j (y := w) (l := 116) (by omega) (by omega)
      have := g_ge (c := 284) p4 K.b3 this (by omega); omega

/-- one wall line, which moves down by 64 with the ant: `3 → 2`, `2 → 1`, `1 → 0` -/
theorem hY64 {F F' : Fam} {K K' : Par} {B : Nat} {c : Int} (hc : 28 ≤ c) (h : ∀ b, GY F K b = g (c + 64) 4 B (g (-28) 4 K.b1 b))
    (h' : ∀ b, GY F' K' b = g c 4 (B + 16) (g (-28) 4 (K.b1 + 32) b)) (h0 : ∀ b, GY F' KB b = g c 4 16 (g (-28) 4 32 b))
    {hp : Bool} (hh : hp = true → 119 < c + 64) (b : Int) :
    ∃ δ, GY F K b = id δ ∧ GY F' K' (b + 64) = GY F' KB (δ + 64) ∧ (hp = true →
      (76 ≤ δ ∧ δ ≤ 115) ∨ (76 ≤ b - sY K ∧ b - sY K ≤ 115) → b - sY K = δ) := by
  simp only [h, h', h0, sY]
  rw [move1 K.b1 32 (r := 16) (by omega) (by omega)]
  generalize hw : g (-28) 4 K.b1 b = w
  refine ⟨g (c + 64) 4 B w, rfl, ?_, ?_⟩
  · by_cases hz : w < 36
    · rw [g_low (c := c + 64) B (by omega)]
      have := low1 32 (s := 64) (by omega) (by omega) (show w < 64 - 28 by omega)
      rw [g_low (c := c) _ (by omega), g_low (c := c) _ (by omega)]
    · have hv : 36 ≤ g (c + 64) 4 B w := g_ge p4 _ (by omega) (by omega)
      rw [high1 32 (by omega) (by omega), high1 32 (by omega) (by omega), g_shift, g_shift, g_add p4]
  · intro hq
    have hh := hh hq
    refine w_eq hw.symm ?_ ?_ ?_
    · intro _; by_cases h : w ≤ 115
      · exact .inl h
      · right; have := g_ge (c := c + 64) p4 B (y := w) (l := 116) (by omega) (by omega); omega
    · intro h; rw [g_low _ (by omega)]
    · intro h; have := g_ge (c := c + 64) p4 B (y := w) (l := 116) (by omega) (by omega); omega

/-- no joints left: the ant moves by 8 per four laps, the line stays, two of its periods are kept in the comparison -/
theorem hY00 {K K' : Par} {B : Nat} (h1 : K'.b1 = K.b1 + 4) (h2 : K.b2 = B + 2) (h2' : K'.b2 = B + 2)
    (h3 : K.b3 = 0) (h3' : K'.b3 = 0) (b : Int) :
    ∃ δ, GY P0.F K b = g 28 4 2 δ ∧ GY P0.F K' (b + 8) = GY P0.F KC (δ + 8) ∧ (false = true →
      (76 ≤ δ ∧ δ ≤ 115) ∨ (76 ≤ b - sY K ∧ b - sY K ≤ 115) → b - sY K = δ) := by
  simp only [GY, P0.F, KC, h1, h2, h2', h3, h3', g_zero]
  rw [move1 K.b1 4 (r := 2) (by omega) (by omega)]
  generalize g (-28) 4 K.b1 b = w
  refine ⟨g 36 4 B w, ?_, ?_, fun h => by cases h⟩
  · unfold g; (repeat' split) <;> omega
  · by_cases hz : w < -20
    · rw [g_low (c := 36) B (by omega)]
      have := low1 4 (s := 8) (by omega) (by omega) (show w < 8 - 28 by omega)
      rw [g_low (c := 28) _ (by omega), g_low (c := 28) _ (by omega)]
    · have hv : -20 ≤ g 36 4 B w := g_ge p4 _ (by omega) (by omega)
      rw [high1 4 (by omega) (by omega), high1 4 (by omega) (by omega), g_shift, g_shift,
        show (28 : Int) + 8 = 36 from rfl, g_add p4]

/-- The step from one block to the next: `t` is the board after the block of the family `F`; seen from the new
position of the ant it is a board of the family `F'`. -/
theorem Rep.next {F F' : Fam} {D N D' N' n n' : Nat} {K K' K0 : Par} {ox oy s : Int} {t : State} {hp : Bool} (ly : Int → Int)
    (hpos : pos t = (24 + s + sX K + ox, s + sY K + oy, 0, 1))
    (hcol : ∀ a b, bd D (GX F K a) (GY F K b) = false →
      t.black (a + ox) (b + oy) = (bd N (GX F K a) (GY F K b) || ex n (a - sX K) (b - sY K)))
    (hx' : sX K' = sX K + 2 * s) (hy' : sY K' = sY K + 2 * s)
    (hex : ∀ u v, ex n u v = ((hp && P1 u v) || ex n' (u - s) (v - s)))
    (hX : ∀ a, ∃ δ, GX F K a = δ ∧ GX F' K' (a + s) = GX F' K0 (δ + s) ∧ (67 ≤ δ ∨ 67 ≤ a - sX K → a - sX K = δ))
    (hY : ∀ b, ∃ δ, GY F K b = ly δ ∧ GY F' K' (b + s) = GY F' K0 (δ + s) ∧ (hp = true →
      (76 ≤ δ ∧ δ ≤ 115) ∨ (76 ≤ b - sY K ∧ b - sY K ≤ 115) → b - sY K = δ))
    (hc : ∀ a b, cell D N D' N' hp a (ly b) (GX F' K0 (a + s)) (GY F' K0 (b + s)) a b = true) :
    Rep F' D' N' n' K' (ox - s) (oy - s) t := by
  refine ⟨?_, fun a' b' hd => ?_⟩
  · rw [hpos, hx', hy']; exact q4 (by omega) (by omega)
  · obtain ⟨a, rfl⟩ : ∃ a, a' = a + s := ⟨a' - s, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, b' = b + s := ⟨b' - s, by omega⟩
    obtain ⟨u, u1, u2, u3⟩ := hX a
    obtain ⟨v, v1, v2, v3⟩ := hY b
    have c := hc u v
    rw [u2, v2] at hd ⊢
    simp only [cell, hd, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at c
    have h := hcol a b (by rw [u1, v1]; exact c.1)
    rw [show a + s + (ox - s) = a + ox by omega, show b + s + (oy - s) = b + oy by omega, h, hex, u1, v1, ← c.2,
      show a + s - sX K' = a - sX K - s by omega, show b + s - sY K' = b - sY K - s by omega, ← Bool.or_assoc]
    have : (hp && P1 (a - sX K) (b - sY K)) = (hp && P1 u v) := by
      cases hp with
      | false => rfl
      | true =>
        rw [Bool.true_and, Bool.true_and, Bool.eq_iff_iff]
        constructor
        · intro h; have := P1_spec h
          rw [← u3 (.inr (by omega)), ← v3 rfl (.inr (by omega))]; exact h
        · intro h; have := P1_spec h
          rw [u3 (.inl (by omega)), v3 rfl (.inl (by omega))]; exact h
    rw [this]
end JointChain
