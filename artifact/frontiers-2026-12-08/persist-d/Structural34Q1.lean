/-
Structural34Q1.lean -- Round 34 pure-kernel results for research track D.

Mission (Round 33 handoff, action 2): prove the **general parametric `q = 1`
tight potential theorem** and instantiate the finite-table potential for the
two tight geometric minima `(2,-7)` and `(3,-8)`.

Section 1-7 prove, for every `a >= 3`, the tight depth bound

    H >= 2*a - (a % 2)

for the oblique drift `(1, -a)` (i.e. `p = a`, `q = 1`), subsuming the Round 33
instances `(1,-4) -> 8`, `(1,-5) -> 9`, `(1,-6) -> 12`, `(1,-7) -> 13`, ... in a
single parametric theorem (Section 7).  The engine is the Round 33 generic
potential lemma `no_drift_of_potential`; the new content is a *parametric*
potential `phi34 a` on the reachable state set at the boundary depth
`H = 2*a - (a%2) - 1`, proved to satisfy the recurrence purely by `omega`
(Section 4-5, no finite table, no `decide` over a list).

Section 8 instantiates the finite-table method (as in `Structural33Pot`) for
`(2,-7) -> 15` and `(3,-8) -> 16`.

Everything below is pure kernel: no `sorry`, no `axiom`, no `native_decide`,
no Mathlib.  The two finite tables use `decide` (kernel reduction) exactly as
`Structural33Pot` does.
-/

import Structural33Pot

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace Structural34Q1

open Structural29 Structural30 Structural31 Structural32 Structural33Pot

/-! ## 1. Generic level-walk helpers -/

/-- Unit point displacement of one step in direction `d`. -/
def u34 (d : Direction) : Point :=
  match d with
  | .east => (1, 0) | .north => (0, 1) | .west => (-1, 0) | .south => (0, -1)

/-- Level change of one step in direction `d` for weights `(p, q)`. -/
def lamPQ (p q : Int) (d : Direction) : Int :=
  match d with
  | .east => p | .north => q | .west => -p | .south => -q

/-- Abstract successor in the level-walk graph for weights `(p, q)`. -/
def succPQ (p q : Int) (s : Int × Direction) (c : Bool) : Int × Direction :=
  (s.1 + lamPQ p q (turn c s.2), turn c s.2)

/-- The boundary depth for the `q = 1` family: `2a - (a%2) - 1`. -/
def H0 (a : Int) : Int := 2 * a - (a % 2) - 1

/-- The top of the "low lane" for the `q = 1` family: `a - 1 - (a%2)`. -/
def mL (a : Int) : Int := a - 1 - (a % 2)

/-! ## 2. The parametric potential `phi34 a` -/

abbrev isEast (a L : Int) : Prop := a + 1 ≤ L ∧ L ≤ H0 a ∧ L % 2 = (a + 1) % 2
abbrev isNLow (a L : Int) : Prop := 1 ≤ L ∧ L ≤ mL a ∧ L % 2 = 1
abbrev isNHigh (a L : Int) : Prop := a + 2 ≤ L ∧ L ≤ H0 a - 1 ∧ L % 2 = a % 2
abbrev isW (a L : Int) : Prop := 0 ≤ L ∧ L ≤ mL a - 1 ∧ L % 2 = 0
abbrev isSLow (a L : Int) : Prop := 1 ≤ L ∧ L ≤ mL a - 2 ∧ L % 2 = 1
abbrev isSHigh (a L : Int) : Prop := a ≤ L ∧ L ≤ H0 a - 1 ∧ L % 2 = a % 2

/-- The reachable state set of the `q = 1` level walk at depth `H0 a`. -/
def S34 (a : Int) (s : Int × Direction) : Prop :=
  match s.2 with
  | .east => isEast a s.1
  | .north => isNLow a s.1 ∨ isNHigh a s.1
  | .west => isW a s.1
  | .south => isSLow a s.1 ∨ isSHigh a s.1

/-- The parametric `q = 1` potential. -/
def phi34 (a : Int) (L : Int) (d : Direction) : Point :=
  match d with
  | .east => (0, L - H0 a)
  | .north => if isNLow a L then (-1, L - mL a) else (0, L - H0 a)
  | .west => (-1, L - mL a)
  | .south => if isSLow a L then (-1, L - mL a) else (0, L - H0 a)

/-! ## 3. `phi34` on each lane -/

theorem phi34_east (a L : Int) : phi34 a L .east = (0, L - H0 a) := by
  simp [phi34]

theorem phi34_west (a L : Int) : phi34 a L .west = (-1, L - mL a) := by
  simp [phi34]

theorem phi34_north_of_low {a L : Int} (h : isNLow a L) :
    phi34 a L .north = (-1, L - mL a) := by
  simp [phi34, h]

theorem phi34_north_of_high {a L : Int} (h : isNHigh a L) :
    phi34 a L .north = (0, L - H0 a) := by
  by_cases hlow : isNLow a L
  · exfalso
    have hle : L ≤ mL a := hlow.2.1
    have hge : a + 2 ≤ L := h.1
    unfold mL at hle
    omega
  · simp [phi34, hlow]

theorem phi34_south_of_low {a L : Int} (h : isSLow a L) :
    phi34 a L .south = (-1, L - mL a) := by
  simp [phi34, h]

theorem phi34_south_of_high {a L : Int} (h : isSHigh a L) :
    phi34 a L .south = (0, L - H0 a) := by
  by_cases hlow : isSLow a L
  · exfalso
    have hle : L ≤ mL a - 2 := hlow.2.1
    have hge : a ≤ L := h.1
    unfold mL at hle
    omega
  · simp [phi34, hlow]

theorem isEast_H0 (a : Int) (ha : 3 ≤ a) : isEast a (H0 a) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold H0 <;> omega

/-! ## 4. The eight transition lemmas -/

theorem trans_east_white {a L : Int} (hs : isEast a L) :
    isSHigh a (L - 1) ∧
      phi34 a (L - 1) .south = addPoint (phi34 a L .east) (0, -1) := by
  have hSH : isSHigh a (L - 1) := by
    refine ⟨?_, ?_, ?_⟩
    · have h : a + 1 ≤ L := hs.1; omega
    · have h : L ≤ H0 a := hs.2.1; omega
    · have h : L % 2 = (a + 1) % 2 := hs.2.2; omega
  constructor
  · exact hSH
  · rw [phi34_south_of_high hSH, phi34_east]
    simp only [addPoint]
    simp
    omega

theorem trans_east_black {a L : Int} (hs : isEast a L) (hleg : L + 1 ≤ H0 a) :
    isNHigh a (L + 1) ∧
      phi34 a (L + 1) .north = addPoint (phi34 a L .east) (0, 1) := by
  have hNH : isNHigh a (L + 1) := by
    refine ⟨?_, ?_, ?_⟩
    · have h : a + 1 ≤ L := hs.1; omega
    · have h : L ≤ H0 a := hs.2.1
      have hleg' : L + 1 ≤ H0 a := hleg
      have hpar : L % 2 = (a + 1) % 2 := hs.2.2
      unfold H0 at h hleg' ⊢
      omega
    · have h : L % 2 = (a + 1) % 2 := hs.2.2; omega
  constructor
  · exact hNH
  · rw [phi34_north_of_high hNH, phi34_east]
    simp only [addPoint]
    simp
    omega

theorem trans_north_low_white {a L : Int} (hs : isNLow a L) :
    isEast a (L + a) ∧
      phi34 a (L + a) .east = addPoint (phi34 a L .north) (1, 0) := by
  have hE : isEast a (L + a) := by
    refine ⟨?_, ?_, ?_⟩
    · have h : 1 ≤ L := hs.1; omega
    · have h : L ≤ mL a := hs.2.1
      unfold H0 at ⊢
      unfold mL at h
      omega
    · have h : L % 2 = 1 := hs.2.2; omega
  constructor
  · exact hE
  · rw [phi34_east, phi34_north_of_low hs]
    simp only [addPoint]
    simp
    unfold H0 mL
    omega

theorem trans_north_high_black {a L : Int} (hs : isNHigh a L) :
    isW a (L - a) ∧
      phi34 a (L - a) .west = addPoint (phi34 a L .north) (-1, 0) := by
  have hW : isW a (L - a) := by
    refine ⟨?_, ?_, ?_⟩
    · have h : a + 2 ≤ L := hs.1; omega
    · have h : L ≤ H0 a - 1 := hs.2.1
      unfold mL at ⊢
      unfold H0 at h
      omega
    · have h : L % 2 = a % 2 := hs.2.2; omega
  constructor
  · exact hW
  · rw [phi34_west, phi34_north_of_high hs]
    simp only [addPoint]
    simp
    unfold H0 mL
    omega

theorem trans_west_white {a L : Int} (hs : isW a L) :
    isNLow a (L + 1) ∧
      phi34 a (L + 1) .north = addPoint (phi34 a L .west) (0, 1) := by
  have hNL : isNLow a (L + 1) := by
    refine ⟨?_, ?_, ?_⟩
    · have h : 0 ≤ L := hs.1; omega
    · have h : L ≤ mL a - 1 := hs.2.1
      unfold mL at h ⊢
      omega
    · have h : L % 2 = 0 := hs.2.2; omega
  constructor
  · exact hNL
  · rw [phi34_north_of_low hNL, phi34_west]
    simp only [addPoint]
    simp
    omega

theorem trans_west_black {a L : Int} (hs : isW a L) (hleg : 0 ≤ L - 1) :
    isSLow a (L - 1) ∧
      phi34 a (L - 1) .south = addPoint (phi34 a L .west) (0, -1) := by
  have hSL : isSLow a (L - 1) := by
    refine ⟨?_, ?_, ?_⟩
    · omega
    · have h : L ≤ mL a - 1 := hs.2.1
      unfold mL at h ⊢
      omega
    · have h : L % 2 = 0 := hs.2.2; omega
  constructor
  · exact hSL
  · rw [phi34_south_of_low hSL, phi34_west]
    simp only [addPoint]
    simp
    omega

theorem trans_south_low_black {a L : Int} (hs : isSLow a L) :
    isEast a (L + a) ∧
      phi34 a (L + a) .east = addPoint (phi34 a L .south) (1, 0) := by
  have hE : isEast a (L + a) := by
    refine ⟨?_, ?_, ?_⟩
    · have h : 1 ≤ L := hs.1; omega
    · have h : L ≤ mL a - 2 := hs.2.1
      unfold H0 at ⊢
      unfold mL at h
      omega
    · have h : L % 2 = 1 := hs.2.2; omega
  constructor
  · exact hE
  · rw [phi34_east, phi34_south_of_low hs]
    simp only [addPoint]
    simp
    unfold H0 mL
    omega

theorem trans_south_high_white {a L : Int} (hs : isSHigh a L) :
    isW a (L - a) ∧
      phi34 a (L - a) .west = addPoint (phi34 a L .south) (-1, 0) := by
  have hW : isW a (L - a) := by
    refine ⟨?_, ?_, ?_⟩
    · have h : a ≤ L := hs.1; omega
    · have h : L ≤ H0 a - 1 := hs.2.1
      unfold mL at ⊢
      unfold H0 at h
      omega
    · have h : L % 2 = a % 2 := hs.2.2; omega
  constructor
  · exact hW
  · rw [phi34_west, phi34_south_of_high hs]
    simp only [addPoint]
    simp
    unfold H0 mL
    omega

/-! ## 5. Closure and recurrence of the parametric potential -/

theorem closure34 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : 3 ≤ a) (hs : S34 a s)
    (hleg : 0 ≤ (succPQ a 1 s c).1 ∧ (succPQ a 1 s c).1 ≤ H0 a) :
    S34 a (succPQ a 1 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      cases c with
      | false =>
          have h := trans_east_white hs
          have hsuc : succPQ a 1 (L, .east) false = (L - 1, .south) := rfl
          rw [hsuc]
          exact Or.inr h.1
      | true =>
          have h := trans_east_black hs (by
            have hsuc : succPQ a 1 (L, .east) true = (L + 1, .north) := rfl
            simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 1 (L, .east) true = (L + 1, .north) := rfl
          rw [hsuc]
          exact Or.inr h.1
  | west =>
      cases c with
      | false =>
          have h := trans_west_white hs
          have hsuc : succPQ a 1 (L, .west) false = (L + 1, .north) := rfl
          rw [hsuc]
          exact Or.inl h.1
      | true =>
          have h := trans_west_black hs (by
            have hsuc : succPQ a 1 (L, .west) true = (L - 1, .south) := rfl
            simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 1 (L, .west) true = (L - 1, .south) := rfl
          rw [hsuc]
          exact Or.inl h.1
  | north =>
      rcases hs with hlow | hhigh
      · cases c with
        | false =>
            have h := trans_north_low_white hlow
            have hsuc : succPQ a 1 (L, .north) false = (L + a, .east) := rfl
            rw [hsuc]
            exact h.1
        | true =>
            exfalso
            have hlt : L - a < 0 := by
              have h : L ≤ mL a := hlow.2.1; unfold mL at h; omega
            have hge : 0 ≤ L - a := by
              have hsuc : succPQ a 1 (L, .north) true = (L - a, .west) := rfl
              simpa [hsuc] using hleg.1
            omega
      · cases c with
        | false =>
            exfalso
            have hgt : H0 a < L + a := by
              have h : a + 2 ≤ L := hhigh.1; unfold H0; omega
            have hle : L + a ≤ H0 a := by
              have hsuc : succPQ a 1 (L, .north) false = (L + a, .east) := rfl
              simpa [hsuc] using hleg.2
            omega
        | true =>
            have h := trans_north_high_black hhigh
            have hsuc : succPQ a 1 (L, .north) true = (L - a, .west) := rfl
            rw [hsuc]
            exact h.1
  | south =>
      rcases hs with hlow | hhigh
      · cases c with
        | false =>
            exfalso
            have hlt : L - a < 0 := by
              have h : L ≤ mL a - 2 := hlow.2.1; unfold mL at h; omega
            have hge : 0 ≤ L - a := by
              have hsuc : succPQ a 1 (L, .south) false = (L - a, .west) := rfl
              simpa [hsuc] using hleg.1
            omega
        | true =>
            have h := trans_south_low_black hlow
            have hsuc : succPQ a 1 (L, .south) true = (L + a, .east) := rfl
            rw [hsuc]
            exact h.1
      · cases c with
        | false =>
            have h := trans_south_high_white hhigh
            have hsuc : succPQ a 1 (L, .south) false = (L - a, .west) := rfl
            rw [hsuc]
            exact h.1
        | true =>
            exfalso
            have hgt : H0 a < L + a := by
              have h : a ≤ L := hhigh.1; unfold H0; omega
            have hle : L + a ≤ H0 a := by
              have hsuc : succPQ a 1 (L, .south) true = (L + a, .east) := rfl
              simpa [hsuc] using hleg.2
            omega

theorem recurrence34 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : 3 ≤ a) (hs : S34 a s)
    (hleg : 0 ≤ (succPQ a 1 s c).1 ∧ (succPQ a 1 s c).1 ≤ H0 a) :
    phi34 a (succPQ a 1 s c).1 (succPQ a 1 s c).2 =
      addPoint (phi34 a s.1 s.2) (u34 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      cases c with
      | false =>
          have h := trans_east_white hs
          have hsuc : succPQ a 1 (L, .east) false = (L - 1, .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_east_black hs (by
            have hsuc : succPQ a 1 (L, .east) true = (L + 1, .north) := rfl
            simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 1 (L, .east) true = (L + 1, .north) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      cases c with
      | false =>
          have h := trans_west_white hs
          have hsuc : succPQ a 1 (L, .west) false = (L + 1, .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_west_black hs (by
            have hsuc : succPQ a 1 (L, .west) true = (L - 1, .south) := rfl
            simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 1 (L, .west) true = (L - 1, .south) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      rcases hs with hlow | hhigh
      · cases c with
        | false =>
            have h := trans_north_low_white hlow
            have hsuc : succPQ a 1 (L, .north) false = (L + a, .east) := rfl
            rw [hsuc]
            exact h.2
        | true =>
            exfalso
            have hlt : L - a < 0 := by
              have h : L ≤ mL a := hlow.2.1; unfold mL at h; omega
            have hge : 0 ≤ L - a := by
              have hsuc : succPQ a 1 (L, .north) true = (L - a, .west) := rfl
              simpa [hsuc] using hleg.1
            omega
      · cases c with
        | false =>
            exfalso
            have hgt : H0 a < L + a := by
              have h : a + 2 ≤ L := hhigh.1; unfold H0; omega
            have hle : L + a ≤ H0 a := by
              have hsuc : succPQ a 1 (L, .north) false = (L + a, .east) := rfl
              simpa [hsuc] using hleg.2
            omega
        | true =>
            have h := trans_north_high_black hhigh
            have hsuc : succPQ a 1 (L, .north) true = (L - a, .west) := rfl
            rw [hsuc]
            exact h.2
  | south =>
      rcases hs with hlow | hhigh
      · cases c with
        | false =>
            exfalso
            have hlt : L - a < 0 := by
              have h : L ≤ mL a - 2 := hlow.2.1; unfold mL at h; omega
            have hge : 0 ≤ L - a := by
              have hsuc : succPQ a 1 (L, .south) false = (L - a, .west) := rfl
              simpa [hsuc] using hleg.1
            omega
        | true =>
            have h := trans_south_low_black hlow
            have hsuc : succPQ a 1 (L, .south) true = (L + a, .east) := rfl
            rw [hsuc]
            exact h.2
      · cases c with
        | false =>
            have h := trans_south_high_white hhigh
            have hsuc : succPQ a 1 (L, .south) false = (L - a, .west) := rfl
            rw [hsuc]
            exact h.2
        | true =>
            exfalso
            have hgt : H0 a < L + a := by
              have h : a ≤ L := hhigh.1; unfold H0; omega
            have hle : L + a ≤ H0 a := by
              have hsuc : succPQ a 1 (L, .south) true = (L + a, .east) := rfl
              simpa [hsuc] using hleg.2
            omega

/-! ## 6. Bridge to the real trajectory -/

theorem lvl_move_generic (p q : Int) (x : Point) (d : Direction) :
    lvl p q (move x d) = lvl p q x + lamPQ p q d := by
  cases d <;> simp only [lamPQ, lvl, move, Int.mul_add, Int.mul_sub, Int.mul_one] <;> omega

theorem subPoint_move_u (x : Point) (d : Direction) :
    subPoint (move x d) x = u34 d := by
  cases d <;> apply Prod.ext <;> simp only [u34, move, subPoint] <;> omega

/-- The trajectory state, at phase `n0 + n`, expressed in level-above-floor
coordinates for the window `[M - H, M]`. -/
def sigmaPQ (p q H : Int) (w : Nat → Bool) (M : Int) (n0 n : Nat) : Int × Direction :=
  (lvl p q (wordPos w (n0 + n)) - (M - H), (wordTrace w (n0 + n)).2)

/-- The abstract successor coincides with the real step. -/
theorem sigmaPQ_succ (p q H : Int) (w : Nat → Bool) (M : Int) (n0 n : Nat) :
    sigmaPQ p q H w M n0 (n + 1) = succPQ p q (sigmaPQ p q H w M n0 n) (w (n0 + n)) := by
  unfold sigmaPQ succPQ
  have harg : n0 + (n + 1) = n0 + n + 1 := by omega
  rw [harg]
  have hpos : wordPos w (n0 + n + 1) =
      move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
  have hdir : (wordTrace w (n0 + n + 1)).2 =
      turn (w (n0 + n)) ((wordTrace w (n0 + n)).2) := rfl
  apply Prod.ext
  · rw [hpos, lvl_move_generic]
    dsimp
    omega
  · simpa using hdir

/-! ## 7. The parametric `q = 1` tight depth bound -/

/-- **Boundary depth is impossible, parametric in `a`.**  A trajectory of drift
`(1, -a)` (`a >= 3`) whose level stays in `[M - (2a - (a%2) - 1), M]`, whose
phase `n0` is at the top level facing east, cannot exist. -/
theorem no_drift_q1_of_depth_H0 {a : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (ha : 3 ≤ a)
    (hper : wordTrace w (n0 + P) =
        (addPoint (1, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a 1 (wordPos w n0) = M)
    (hmax : ∀ m, lvl a 1 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (2 * a - (a % 2) - 1) ≤ lvl a 1 (wordPos w m)) :
    False := by
  let H : Int := 2 * a - (a % 2) - 1
  have hmem : ∀ n, S34 a (sigmaPQ a 1 H w M n0 n) := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - H) = H := by dsimp [H]; omega
        rw [hH]
        dsimp [H]
        exact isEast_H0 a ha
    | succ n ih =>
        have hσ := sigmaPQ_succ a 1 H w M n0 n
        rw [hσ]
        exact closure34 (a := a) (s := sigmaPQ a 1 H w M n0 n) (c := w (n0 + n)) ha ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1))
              dsimp [H]
              omega
            · have := hmax (n0 + (n + 1))
              dsimp [H, H0]
              omega)
  have hstep : ∀ n, phi34 a (sigmaPQ a 1 H w M n0 (n + 1)).1 (sigmaPQ a 1 H w M n0 (n + 1)).2 =
      addPoint (phi34 a (sigmaPQ a 1 H w M n0 n).1 (sigmaPQ a 1 H w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ a 1 H w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence34 (a := a) (s := sigmaPQ a 1 H w M n0 n) (c := w (n0 + n)) ha (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1))
          dsimp [H]
          omega
        · have := hmax (n0 + (n + 1))
          dsimp [H, H0]
          omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi34 a (sigmaPQ a 1 H w M n0 n).1 (sigmaPQ a 1 H w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u34 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ a 1 H w M n0 P = sigmaPQ a 1 H w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (1, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl a 1 (addPoint (1, -a) (wordPos w n0)) = lvl a 1 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (1, -a) := by
    have hpos : wordPos w (n0 + P) = addPoint (1, -a) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ a 1 H w M n0 n)
    (Φ := phi34 a) (P := P) (w := w) (v := (1, -a))
    hperσ hdrift (by intro h; have hf := congrArg Prod.fst h; omega) hstep

/-- **Tight parametric `q = 1` depth bound.**  For every `a >= 3`, every
`ConsistentWord` of drift `(1, -a)` has level depth at least `2a - (a%2)`. -/
theorem q1_depth_bound {a : Int} {P : Nat} {w : Nat → Bool}
    (ha : 3 ≤ a) (h : ConsistentWord P w) (hdrift : wordDrift P w = (1, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a 1 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a 1 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a 1 (wordPos (repeatWord P w) m)) :
    2 * a - (a % 2) ≤ H := by
  by_cases hlt : H < 2 * a - (a % 2)
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := 1) (P := P) (w := w) (M := M)
        (by decide) (by omega) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hminH0 : ∀ m, M - (2 * a - (a % 2) - 1) ≤ lvl a 1 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 2 * a - (a % 2) - 1 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (1, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_q1_of_depth_H0 (a := a) (P := P) (w := w') (M := M) (n0 := n0)
      ha hper hdir0 hlev0 hmax hminH0
  · omega

/-! ## 8. Finite-table instances `(2,-7)` and `(3,-8)` -/

/- ### 8.1 `(2,-7)` (`p = 7`, `q = 2`): tight depth `15` -/

/-- The 20 reachable states at depth `H = 14` for `(2,-7)`. -/
def S27 : List (Int × Direction) :=
  [(14, .east), (12, .south), (5, .west), (7, .north), (3, .south),
   (0, .west), (10, .east), (2, .north), (8, .south), (12, .north),
   (9, .east), (1, .west), (7, .south), (11, .north), (3, .north),
   (4, .west), (6, .north), (2, .south), (13, .east), (11, .south)]

/-- The potential `phi27` at depth `H = 14` for `(2,-7)`. -/
def phi27 (L : Int) (d : Direction) : Point :=
  match d with
  | .east =>
      if L = 14 then (0, 0) else if L = 10 then (0, -2)
      else if L = 9 then (-1, 1) else if L = 13 then (-1, 3) else (0, 0)
  | .north =>
      if L = 7 then (-1, 0) else if L = 2 then (-2, 1)
      else if L = 12 then (0, -1) else if L = 11 then (-1, 2)
      else if L = 3 then (-1, -2) else if L = 6 then (-2, 3) else (0, 0)
  | .west =>
      if L = 5 then (-1, -1) else if L = 0 then (-2, 0)
      else if L = 1 then (-1, -3) else if L = 4 then (-2, 2) else (0, 0)
  | .south =>
      if L = 12 then (0, -1) else if L = 3 then (-1, -2)
      else if L = 8 then (0, -3) else if L = 7 then (-1, 0)
      else if L = 2 then (-2, 1) else if L = 11 then (-1, 2) else (0, 0)

/-- Finite check: `S27` is closed under legal successors. -/
def closure27Check (c : Bool) : Bool :=
  S27.all (fun s =>
    decide (¬ (0 ≤ (succPQ 7 2 s c).1 ∧ (succPQ 7 2 s c).1 ≤ 14))
      || decide (succPQ 7 2 s c ∈ S27))

/-- Finite check: `phi27` satisfies the recurrence on every legal edge. -/
def recurrence27Check (c : Bool) : Bool :=
  S27.all (fun s =>
    decide (¬ (0 ≤ (succPQ 7 2 s c).1 ∧ (succPQ 7 2 s c).1 ≤ 14))
      || decide (phi27 (succPQ 7 2 s c).1 (succPQ 7 2 s c).2 =
          addPoint (phi27 s.1 s.2) (u34 (turn c s.2))))

theorem closure27Check_false : closure27Check false = true := by decide
theorem closure27Check_true : closure27Check true = true := by decide
theorem recurrence27Check_false : recurrence27Check false = true := by decide
theorem recurrence27Check_true : recurrence27Check true = true := by decide

theorem start27_mem : (14, .east) ∈ S27 := by decide

theorem closure27 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S27) (hleg : 0 ≤ (succPQ 7 2 s c).1 ∧ (succPQ 7 2 s c).1 ≤ 14) :
    succPQ 7 2 s c ∈ S27 := by
  cases c with
  | false =>
      have hall := (List.all_eq_true.mp closure27Check_false) s hs
      simp only [Bool.or_eq_true] at hall
      rcases hall with hneg | hmem
      · have hneg' : ¬ (0 ≤ (succPQ 7 2 s false).1 ∧ (succPQ 7 2 s false).1 ≤ 14) :=
          of_decide_eq_true hneg
        exact False.elim (hneg' hleg)
      · exact of_decide_eq_true hmem
  | true =>
      have hall := (List.all_eq_true.mp closure27Check_true) s hs
      simp only [Bool.or_eq_true] at hall
      rcases hall with hneg | hmem
      · have hneg' : ¬ (0 ≤ (succPQ 7 2 s true).1 ∧ (succPQ 7 2 s true).1 ≤ 14) :=
          of_decide_eq_true hneg
        exact False.elim (hneg' hleg)
      · exact of_decide_eq_true hmem

theorem recurrence27 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S27) (hleg : 0 ≤ (succPQ 7 2 s c).1 ∧ (succPQ 7 2 s c).1 ≤ 14) :
    phi27 (succPQ 7 2 s c).1 (succPQ 7 2 s c).2 =
      addPoint (phi27 s.1 s.2) (u34 (turn c s.2)) := by
  cases c with
  | false =>
      have hall := (List.all_eq_true.mp recurrence27Check_false) s hs
      simp only [Bool.or_eq_true] at hall
      rcases hall with hneg | hmem
      · have hneg' : ¬ (0 ≤ (succPQ 7 2 s false).1 ∧ (succPQ 7 2 s false).1 ≤ 14) :=
          of_decide_eq_true hneg
        exact False.elim (hneg' hleg)
      · exact of_decide_eq_true hmem
  | true =>
      have hall := (List.all_eq_true.mp recurrence27Check_true) s hs
      simp only [Bool.or_eq_true] at hall
      rcases hall with hneg | hmem
      · have hneg' : ¬ (0 ≤ (succPQ 7 2 s true).1 ∧ (succPQ 7 2 s true).1 ≤ 14) :=
          of_decide_eq_true hneg
        exact False.elim (hneg' hleg)
      · exact of_decide_eq_true hmem

/-- **Depth `14` is impossible for `(2,-7)`.** -/
theorem no_drift_two_seven_of_depth_fourteen {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (hper : wordTrace w (n0 + P) =
        (addPoint (2, -7) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl 7 2 (wordPos w n0) = M)
    (hmax : ∀ m, lvl 7 2 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - 14 ≤ lvl 7 2 (wordPos w m)) :
    False := by
  have hmem : ∀ n, sigmaPQ 7 2 14 w M n0 n ∈ S27 := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have h14 : M - (M - 14) = 14 := by omega
        rw [h14]
        decide
    | succ n ih =>
        have hσ := sigmaPQ_succ 7 2 14 w M n0 n
        rw [hσ]
        exact closure27 (s := sigmaPQ 7 2 14 w M n0 n) (c := w (n0 + n)) ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1))
              omega
            · have := hmax (n0 + (n + 1))
              omega)
  have hstep : ∀ n, phi27 (sigmaPQ 7 2 14 w M n0 (n + 1)).1 (sigmaPQ 7 2 14 w M n0 (n + 1)).2 =
      addPoint (phi27 (sigmaPQ 7 2 14 w M n0 n).1 (sigmaPQ 7 2 14 w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ 7 2 14 w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence27 (s := sigmaPQ 7 2 14 w M n0 n) (c := w (n0 + n)) (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1))
          omega
        · have := hmax (n0 + (n + 1))
          omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi27 (sigmaPQ 7 2 14 w M n0 n).1 (sigmaPQ 7 2 14 w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u34 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ 7 2 14 w M n0 P = sigmaPQ 7 2 14 w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (2, -7) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl 7 2 (addPoint (2, -7) (wordPos w n0)) = lvl 7 2 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (2, -7) := by
    have hpos : wordPos w (n0 + P) = addPoint (2, -7) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ 7 2 14 w M n0 n)
    (Φ := phi27) (P := P) (w := w) (v := (2, -7))
    hperσ hdrift (by decide) hstep

/-- **Tight depth bound for `(2,-7)`:** every `ConsistentWord` of drift `(2,-7)`
has level depth at least `15`. -/
theorem two_seven_depth_fifteen {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (2, -7))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 7 2 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 7 2 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 7 2 (wordPos (repeatWord P w) m)) :
    15 ≤ H := by
  by_cases hlt : H < 15
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := 7) (b := 2) (P := P) (w := w) (M := M)
        (by decide) (by decide) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hmin14 : ∀ m, M - 14 ≤ lvl 7 2 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 14 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (2, -7) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_two_seven_of_depth_fourteen (P := P) (w := w') (M := M) (n0 := n0)
      hper hdir0 hlev0 hmax hmin14
  · omega

/- ### 8.2 `(3,-8)` (`p = 8`, `q = 3`): tight depth `16` -/

/-- The 20 reachable states at depth `H = 15` for `(3,-8)`. -/
def S38 : List (Int × Direction) :=
  [(15, .east), (12, .south), (4, .west), (7, .north), (1, .south),
   (9, .east), (6, .south), (12, .north), (14, .east), (11, .south),
   (3, .west), (6, .north), (0, .south), (8, .east), (5, .south),
   (11, .north), (13, .east), (10, .south), (2, .west), (5, .north)]

/-- The potential `phi38` at depth `H = 15` for `(3,-8)`. -/
def phi38 (L : Int) (d : Direction) : Point :=
  match d with
  | .east =>
      if L = 15 then (0, 0) else if L = 9 then (0, -2)
      else if L = 14 then (1, -3) else if L = 8 then (1, -5)
      else if L = 13 then (2, -6) else (0, 0)
  | .north =>
      if L = 7 then (-1, 0) else if L = 12 then (0, -1)
      else if L = 6 then (0, -3) else if L = 11 then (1, -4)
      else if L = 5 then (1, -6) else (0, 0)
  | .west =>
      if L = 4 then (-1, -1) else if L = 3 then (0, -4)
      else if L = 2 then (1, -7) else (0, 0)
  | .south =>
      if L = 12 then (0, -1) else if L = 1 then (-1, -2)
      else if L = 6 then (0, -3) else if L = 11 then (1, -4)
      else if L = 0 then (0, -5) else if L = 5 then (1, -6)
      else if L = 10 then (2, -7) else (0, 0)

/-- Finite check: `S38` is closed under legal successors. -/
def closure38Check (c : Bool) : Bool :=
  S38.all (fun s =>
    decide (¬ (0 ≤ (succPQ 8 3 s c).1 ∧ (succPQ 8 3 s c).1 ≤ 15))
      || decide (succPQ 8 3 s c ∈ S38))

/-- Finite check: `phi38` satisfies the recurrence on every legal edge. -/
def recurrence38Check (c : Bool) : Bool :=
  S38.all (fun s =>
    decide (¬ (0 ≤ (succPQ 8 3 s c).1 ∧ (succPQ 8 3 s c).1 ≤ 15))
      || decide (phi38 (succPQ 8 3 s c).1 (succPQ 8 3 s c).2 =
          addPoint (phi38 s.1 s.2) (u34 (turn c s.2))))

theorem closure38Check_false : closure38Check false = true := by decide
theorem closure38Check_true : closure38Check true = true := by decide
theorem recurrence38Check_false : recurrence38Check false = true := by decide
theorem recurrence38Check_true : recurrence38Check true = true := by decide

theorem start38_mem : (15, .east) ∈ S38 := by decide

theorem closure38 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S38) (hleg : 0 ≤ (succPQ 8 3 s c).1 ∧ (succPQ 8 3 s c).1 ≤ 15) :
    succPQ 8 3 s c ∈ S38 := by
  cases c with
  | false =>
      have hall := (List.all_eq_true.mp closure38Check_false) s hs
      simp only [Bool.or_eq_true] at hall
      rcases hall with hneg | hmem
      · have hneg' : ¬ (0 ≤ (succPQ 8 3 s false).1 ∧ (succPQ 8 3 s false).1 ≤ 15) :=
          of_decide_eq_true hneg
        exact False.elim (hneg' hleg)
      · exact of_decide_eq_true hmem
  | true =>
      have hall := (List.all_eq_true.mp closure38Check_true) s hs
      simp only [Bool.or_eq_true] at hall
      rcases hall with hneg | hmem
      · have hneg' : ¬ (0 ≤ (succPQ 8 3 s true).1 ∧ (succPQ 8 3 s true).1 ≤ 15) :=
          of_decide_eq_true hneg
        exact False.elim (hneg' hleg)
      · exact of_decide_eq_true hmem

theorem recurrence38 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S38) (hleg : 0 ≤ (succPQ 8 3 s c).1 ∧ (succPQ 8 3 s c).1 ≤ 15) :
    phi38 (succPQ 8 3 s c).1 (succPQ 8 3 s c).2 =
      addPoint (phi38 s.1 s.2) (u34 (turn c s.2)) := by
  cases c with
  | false =>
      have hall := (List.all_eq_true.mp recurrence38Check_false) s hs
      simp only [Bool.or_eq_true] at hall
      rcases hall with hneg | hmem
      · have hneg' : ¬ (0 ≤ (succPQ 8 3 s false).1 ∧ (succPQ 8 3 s false).1 ≤ 15) :=
          of_decide_eq_true hneg
        exact False.elim (hneg' hleg)
      · exact of_decide_eq_true hmem
  | true =>
      have hall := (List.all_eq_true.mp recurrence38Check_true) s hs
      simp only [Bool.or_eq_true] at hall
      rcases hall with hneg | hmem
      · have hneg' : ¬ (0 ≤ (succPQ 8 3 s true).1 ∧ (succPQ 8 3 s true).1 ≤ 15) :=
          of_decide_eq_true hneg
        exact False.elim (hneg' hleg)
      · exact of_decide_eq_true hmem

/-- **Depth `15` is impossible for `(3,-8)`.** -/
theorem no_drift_three_eight_of_depth_fifteen {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (hper : wordTrace w (n0 + P) =
        (addPoint (3, -8) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl 8 3 (wordPos w n0) = M)
    (hmax : ∀ m, lvl 8 3 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - 15 ≤ lvl 8 3 (wordPos w m)) :
    False := by
  have hmem : ∀ n, sigmaPQ 8 3 15 w M n0 n ∈ S38 := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have h15 : M - (M - 15) = 15 := by omega
        rw [h15]
        decide
    | succ n ih =>
        have hσ := sigmaPQ_succ 8 3 15 w M n0 n
        rw [hσ]
        exact closure38 (s := sigmaPQ 8 3 15 w M n0 n) (c := w (n0 + n)) ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin (n0 + (n + 1))
              omega
            · have := hmax (n0 + (n + 1))
              omega)
  have hstep : ∀ n, phi38 (sigmaPQ 8 3 15 w M n0 (n + 1)).1 (sigmaPQ 8 3 15 w M n0 (n + 1)).2 =
      addPoint (phi38 (sigmaPQ 8 3 15 w M n0 n).1 (sigmaPQ 8 3 15 w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ 8 3 15 w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence38 (s := sigmaPQ 8 3 15 w M n0 n) (c := w (n0 + n)) (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin (n0 + (n + 1))
          omega
        · have := hmax (n0 + (n + 1))
          omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi38 (sigmaPQ 8 3 15 w M n0 n).1 (sigmaPQ 8 3 15 w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u34 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  have hperσ : sigmaPQ 8 3 15 w M n0 P = sigmaPQ 8 3 15 w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -8) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0' := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0'
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl 8 3 (addPoint (3, -8) (wordPos w n0)) = lvl 8 3 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (3, -8) := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -8) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaPQ 8 3 15 w M n0 n)
    (Φ := phi38) (P := P) (w := w) (v := (3, -8))
    hperσ hdrift (by decide) hstep

/-- **Tight depth bound for `(3,-8)`:** every `ConsistentWord` of drift `(3,-8)`
has level depth at least `16`. -/
theorem three_eight_depth_sixteen {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -8))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 8 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 8 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 8 3 (wordPos (repeatWord P w) m)) :
    16 ≤ H := by
  by_cases hlt : H < 16
  · exfalso
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := 8) (b := 3) (P := P) (w := w) (M := M)
        (by decide) (by decide) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hmin15 : ∀ m, M - 15 ≤ lvl 8 3 (wordPos w' m) := by
      intro m
      dsimp [w']
      have hHm := hH m
      have hlt' : H ≤ 15 := by omega
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (3, -8) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_three_eight_of_depth_fifteen (P := P) (w := w') (M := M) (n0 := n0)
      hper hdir0 hlev0 hmax hmin15
  · omega

end Structural34Q1
end LangtonsAnt
