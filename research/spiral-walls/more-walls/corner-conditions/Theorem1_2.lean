/-!
# Theorems 1 & 2 of `corner-conditions/REPORT.md` — Pure-Kernel Lean 4 Formalization

Self-contained, pure-kernel Lean 4 formalization (zero `sorry`, zero `axiom`,
zero `native_decide`, zero `Classical.choice`) of:
1. **Theorem 1 (Wall-Shift Asymmetry):**
   - Eastbound `{B, X_k}` wall A shifts by `Δ_A = (-1, 1)` per lap.
   - Its 90° CW rotation (southbound wall B) shifts by `Δ_B = (1, 1)` per lap.
   - Relative to the convex corner shift `σ_1 = (1, 1)`:
     wall A shifts by `(-2, 0)` (2 new columns per lap, width `2m` over `m` laps),
     while wall B shifts by `(0, 0)` (stationary, 0 new columns per lap!).
2. **Theorem 2 (Exact Trail Conservation & Mod-4 Law for `{B, X_k}` Repeating Corners):**
   - Piece alphabet `Piece = B | X (k : Nat)` with width `w(B) = 2`, `w(X k) = 6 + 2k`,
     turn excess `δ(B) = 0`, `δ(X k) = 4`.
   - Exact width identity: `W(a) = 2 * n_B(a) + 6 * n_X(a) + 2 * Σ k`, so `W(a) = 2m` implies
     `m = n_B(a) + 3 * n_X(a) + Σ k`.
   - Exact Wall-A strip invariant `Φ_A(a, 0)` and exact trail formula `T_m`.
   - **Theorem 2(c) (Mod-4 Trail Congruence):** Reducing modulo 4 cancels `M`, `v_max`,
     even `v_A`, `v_B`, piece ordering, and all of `b`, leaving:
     `T_m ≡ -m + n_X(a) + 2 * Σ k ≡ 3 * n_B(a) + 2 * n_X(a) + Σ k (mod 4)`.
   - **Corollaries:**
     - White-wake `a = B^m`: `T_m ≡ 3m (mod 4)` (in particular `m = 1` and `T_1 ≥ 0` forces `T_1 ≥ 3`,
       and white trail `T_m = 0` forces `4 ∣ m`).
     - Single `X_k` (`a = [X k]`, `m = k + 3`): `T_{k+3} ≡ k + 2 (mod 4)`.
-/

set_option autoImplicit false

namespace CornerConditions.Theorem1_2

/-! ## 1. Theorem 1: Wall-Shift Asymmetry -/

abbrev Vec := Int × Int

def rot90CW (v : Vec) : Vec := (v.2, -v.1)
def vsub (u v : Vec) : Vec := (u.1 - v.1, u.2 - v.2)
def vscale (m : Int) (v : Vec) : Vec := (m * v.1, m * v.2)

def deltaA : Vec := (-1, 1)
def deltaB : Vec := rot90CW deltaA
def cornerShift1 : Vec := (1, 1)

theorem theorem1_wall_shift_asymmetry (m : Int) :
    deltaB = (1, 1) ∧
    vsub deltaA cornerShift1 = (-2, 0) ∧
    vsub deltaB cornerShift1 = (0, 0) ∧
    vsub (vscale m deltaA) (vscale m cornerShift1) = (-2 * m, 0) ∧
    vsub (vscale m deltaB) (vscale m cornerShift1) = (0, 0) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp [deltaA, cornerShift1, vsub, vscale]; omega
  · simp [deltaB, deltaA, rot90CW, cornerShift1, vsub, vscale]

/-! ## 2. `{B, X_k}` Piece Alphabet & Block Accounting -/

inductive Piece where
  | B : Piece
  | X : Nat → Piece
  deriving DecidableEq, Repr

def Piece.width : Piece → Nat
  | .B => 2
  | .X k => 6 + 2 * k

def Piece.turnExcess : Piece → Int
  | .B => 0
  | .X _ => 4

def blockWidth : List Piece → Nat
  | [] => 0
  | p :: ps => p.width + blockWidth ps

def countB : List Piece → Nat
  | [] => 0
  | .B :: ps => 1 + countB ps
  | .X _ :: ps => countB ps

def countX : List Piece → Nat
  | [] => 0
  | .B :: ps => countX ps
  | .X _ :: ps => 1 + countX ps

def sumK : List Piece → Nat
  | [] => 0
  | .B :: ps => sumK ps
  | .X k :: ps => k + sumK ps

/-- Exact width decomposition of any `{B, X_k}` block. -/
theorem blockWidth_eq (a : List Piece) :
    blockWidth a = 2 * countB a + 6 * countX a + 2 * sumK a := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | B => simp [blockWidth, Piece.width, countB, countX, sumK, ih]; omega
    | X k => simp [blockWidth, Piece.width, countB, countX, sumK, ih]; omega

/-- If a block `a` has total width `2m`, then `m = n_B(a) + 3 * n_X(a) + Σ k`. -/
theorem laps_eq_of_width (a : List Piece) (m : Nat) (hw : blockWidth a = 2 * m) :
    m = countB a + 3 * countX a + sumK a := by
  have h := blockWidth_eq a
  omega

/-- Every piece has even width, so starting offsets `x_r` of pieces in a block starting at 0 are all even. -/
theorem blockWidth_even (a : List Piece) : blockWidth a % 2 = 0 := by
  have h := blockWidth_eq a
  omega

/-- Sum of `x_r + k` over all `X_k` pieces in `a` starting at offset `off`. -/
def sumXOffsetK (off : Nat) : List Piece → Nat
  | [] => 0
  | .B :: ps => sumXOffsetK (off + 2) ps
  | .X k :: ps => (off + k) + sumXOffsetK (off + 6 + 2 * k) ps

/-- Parity of `sumXOffsetK`: since every piece has even width, when `off` is even,
    `sumXOffsetK off a ≡ sumK a (mod 2)`. -/
theorem sumXOffsetK_mod2 (off : Nat) (a : List Piece) (heven : off % 2 = 0) :
    sumXOffsetK off a % 2 = sumK a % 2 := by
  induction a generalizing off with
  | nil => simp [sumXOffsetK, sumK]
  | cons p ps ih =>
    cases p with
    | B =>
      simp only [sumXOffsetK, sumK]
      exact ih (off + 2) (by omega)
    | X k =>
      simp only [sumXOffsetK, sumK]
      have hsub := ih (off + 6 + 2 * k) (by omega)
      omega

/-- Exact Wall-A strip invariant `Φ_A(a, 0)` from Theorem 2(b) of `REPORT.md`. -/
def phiA (m : Nat) (a : List Piece) : Int :=
  (m : Int) + 4 * (m : Int) * (countX a : Int) - 5 * (countX a : Int) - 2 * (sumXOffsetK 0 a : Int)

/-- Modulo-4 reduction of `Φ_A(a, 0)`: independent of piece ordering! -/
theorem phiA_mod4 (m : Nat) (a : List Piece) :
    phiA m a % 4 = ((m : Int) - (countX a : Int) - 2 * (sumK a : Int)) % 4 := by
  unfold phiA
  have hpar : (sumXOffsetK 0 a) % 2 = sumK a % 2 := sumXOffsetK_mod2 0 a rfl
  have h4 : 4 * (m : Int) * (countX a : Int) = 4 * ((m : Int) * (countX a : Int)) := Int.mul_assoc _ _ _
  rw [h4]
  omega

/-! ## 3. Theorem 2(b) & 2(c): Exact Trail Formula and Mod-4 Congruence -/

/-- The exact trail black-square count `T_m(v_A, v_B - 2)` from Theorem 2(b) of `REPORT.md`,
    given total corner turn excess `sumTurnExcess = ∑_{t=0}^{m-1} (#R(w_t) - #L(w_t))`,
    number of copies `M` of `a` west of the corner, wall-B `X_k` count `NX_B`, and `v_A`. -/
def trailCount (m M NX_B : Nat) (vA sumTurnExcess : Int) (a : List Piece) : Int :=
  sumTurnExcess - 4 * (M : Int) * (m : Int) * (countX a : Int)
    - 4 * (m : Int) * (NX_B : Int) - 2 * vA * (countX a : Int) - phiA m a - (m : Int)

/-- **Theorem 2(c): Modulo-4 Trail Law.**
    Whenever each of the `m` laps starts heading `E` and ends heading `S` (so each lap's
    turn excess is `≡ +1 (mod 4)`, hence `sumTurnExcess ≡ m (mod 4)`), and `v_A` is even,
    `T_m` modulo 4 depends ONLY on `(n_B(a), n_X(a), Σ k)` — cancelling `M`, `NX_B`, `v_A`,
    piece ordering in `a`, and all of wall `b`! -/
theorem theorem2c_mod4_trail_law (m M NX_B : Nat) (vA sumTurnExcess : Int) (a : List Piece)
    (hw : blockWidth a = 2 * m)
    (hturn : sumTurnExcess % 4 = (m : Int) % 4)
    (hvA : vA % 2 = 0) :
    trailCount m M NX_B vA sumTurnExcess a % 4 =
      ((-(m : Int) + (countX a : Int) + 2 * (sumK a : Int)) % 4) ∧
    trailCount m M NX_B vA sumTurnExcess a % 4 =
      ((3 * (countB a : Int) + 2 * (countX a : Int) + (sumK a : Int)) % 4) := by
  have hm : m = countB a + 3 * countX a + sumK a := laps_eq_of_width a m hw
  have hphi := phiA_mod4 m a
  have h4a : 4 * (M : Int) * (m : Int) * (countX a : Int) =
      4 * ((M : Int) * (m : Int) * (countX a : Int)) := by simp [Int.mul_assoc]
  have h4b : 4 * (m : Int) * (NX_B : Int) = 4 * ((m : Int) * (NX_B : Int)) := Int.mul_assoc _ _ _
  have hvA2 : vA = 2 * (vA / 2) := by omega
  have h4c : 2 * vA * (countX a : Int) = 4 * ((vA / 2) * (countX a : Int)) := by
    conv => lhs; rw [hvA2]
    have : 2 * (2 * (vA / 2)) = 4 * (vA / 2) := by omega
    rw [this, Int.mul_assoc]
  unfold trailCount
  rw [h4a, h4b, h4c]
  constructor <;> omega

/-- Shifting `v_A` from even to odd shifts `T_m mod 4` by `2 * n_X(a) mod 4`. -/
theorem theorem2c_odd_vA_shift (m M NX_B : Nat) (vA sumTurnExcess : Int) (a : List Piece) :
    (trailCount m M NX_B (vA + 1) sumTurnExcess a - trailCount m M NX_B vA sumTurnExcess a) % 4 =
      (2 * (countX a : Int)) % 4 := by
  unfold trailCount
  have hmul : 2 * (vA + 1) * (countX a : Int) = 2 * vA * (countX a : Int) + 2 * (countX a : Int) := by
    rw [Int.mul_add, Int.mul_one, Int.add_mul]
  rw [hmul]
  omega

/-! ## 4. Theorem 2(d): Corollaries for White-Wake `B^m` and Single `X_k` -/

def repeatB : Nat → List Piece
  | 0 => []
  | m + 1 => .B :: repeatB m

theorem repeatB_stats (m : Nat) :
    blockWidth (repeatB m) = 2 * m ∧ countB (repeatB m) = m ∧ countX (repeatB m) = 0 ∧ sumK (repeatB m) = 0 := by
  induction m with
  | zero => simp [repeatB, blockWidth, countB, countX, sumK]
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    simp [repeatB, blockWidth, Piece.width, countB, countX, sumK, h1, h2, h3, h4]
    omega

/-- **White-wake `B^m → B^∞` corollary:**
    `T_m ≡ 3m (mod 4)`. In particular:
    - For `m = 1` and `T_1 ≥ 0`, `T_1 ≥ 3`.
    - For a white interior trail (`T_m = 0`), `4 ∣ m` (i.e., `m % 4 = 0`). -/
theorem white_wake_corollaries (m M NX_B : Nat) (vA sumTurnExcess : Int)
    (hturn : sumTurnExcess % 4 = (m : Int) % 4)
    (hvA : vA % 2 = 0) :
    trailCount m M NX_B vA sumTurnExcess (repeatB m) % 4 = (3 * (m : Int)) % 4 ∧
    (m = 1 → 0 ≤ trailCount m M NX_B vA sumTurnExcess (repeatB m) →
      3 ≤ trailCount m M NX_B vA sumTurnExcess (repeatB m)) ∧
    (trailCount m M NX_B vA sumTurnExcess (repeatB m) = 0 → m % 4 = 0) := by
  have ⟨hw, hB, hX, hK⟩ := repeatB_stats m
  have ⟨_, hmod⟩ := theorem2c_mod4_trail_law m M NX_B vA sumTurnExcess (repeatB m) hw hturn hvA
  rw [hB, hX, hK] at hmod
  refine ⟨by omega, ?_, ?_⟩
  · intro hm1 hnn; subst hm1; omega
  · intro h0; rw [h0] at hmod; omega

/-- **Single `X_k` corollary (`a = [X k]`, `m = k + 3`):**
    `T_{k+3} ≡ k + 2 (mod 4)`. -/
theorem single_Xk_corollary (k M NX_B : Nat) (vA sumTurnExcess : Int)
    (hturn : sumTurnExcess % 4 = ((k + 3 : Nat) : Int) % 4)
    (hvA : vA % 2 = 0) :
    trailCount (k + 3) M NX_B vA sumTurnExcess [.X k] % 4 = ((k : Int) + 2) % 4 := by
  have hw : blockWidth [.X k] = 2 * (k + 3) := by
    simp [blockWidth, Piece.width]; omega
  have ⟨_, hmod⟩ := theorem2c_mod4_trail_law (k + 3) M NX_B vA sumTurnExcess [.X k] hw hturn hvA
  simp [countB, countX, sumK] at hmod
  omega

end CornerConditions.Theorem1_2

#print axioms CornerConditions.Theorem1_2.theorem1_wall_shift_asymmetry
#print axioms CornerConditions.Theorem1_2.blockWidth_eq
#print axioms CornerConditions.Theorem1_2.theorem2c_mod4_trail_law
#print axioms CornerConditions.Theorem1_2.white_wake_corollaries
#print axioms CornerConditions.Theorem1_2.single_Xk_corollary
