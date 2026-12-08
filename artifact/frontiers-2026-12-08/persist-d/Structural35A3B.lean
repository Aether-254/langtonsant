/-
Structural35A3B.lean -- Round 35 pure-kernel results for research track D.

Mission (front D R35): close the last boundary of the Case II oblique drift
family `(b, -a)` (`0 < b < a`), namely `a = 3*b`.

Round 33 (`Structural33Gap`) proved

    a + 2*b + 1 <= H      for all `2*b < a` with `a != 3*b`,

and observed that on the boundary `a = 3*b` the depth `a + 2*b = 5*b` is
geometrically attained by a six-step closed walk of displacement
`(1,-3) = (b,-a)/b`; hence no bound `a + 2*b + 1` can hold there.  This file
proves the exact sharp boundary:

    a + 2*b <= H          for all `b > 0` at `a = 3*b`,

i.e. depth `5*b - 1` is impossible.  Combining with Round 33 yields a
zero-exception Case II theorem valid on the whole range `2*b < a`:

    a + 2*b <= H          universally,
    a + 2*b + 1 <= H      whenever additionally `a != 3*b`.

The mechanism.  Put `p = a = 3*b`, `q = b`, and describe the trajectory by its
*level above the window floor*, `L = lvl p q - (M - H)`, with `H = 5*b - 1`.
From the top-east state `(5*b-1, E)` the legal transitions form the closed
4-cycle

    (5*b-1, E) --w--> (4*b-1, S) --w--> (b-1, W) --w--> (2*b-1, N) --w--> (5*b-1, E)

(all four black moves leave the window), whose point displacement is

    (0,-1) + (-1,0) + (0,1) + (1,0) = (0,0).

The symbolic potential

    phi(b, L, E) = (0,0),     phi(b, L, N) = (-1,0),
    phi(b, L, W) = (-1,-1),   phi(b, L, S) = (0,-1)

satisfies `Phi(s') = Phi(s) + u(d')` on every legal edge of this four-state set;
the verification is pure `omega` over the symbolic weight `b` (no finite table,
no `decide`).  Round 33's generic lemma `no_drift_of_potential` then forces the
drift `(b,-3*b)` to vanish, contradicting `b > 0`.

Contents
  Section 1  the boundary state set `S35` and the symbolic potential `phi35`.
  Section 2  the four white transitions and the four illegal black moves.
  Section 3  closure and the potential recurrence on `S35`.
  Section 4  the bridge to the real trajectory; depth `5b-1` is impossible.
  Section 5  the sharp boundary depth bound `a + 2b <= H`.
  Section 6  the unified zero-exception Case II theorem (depth and spread).
  Section 7  instances `(1,-3) -> 5` and `(2,-6) -> 10`.

Everything below is pure kernel: no `sorry`, no `axiom`, no `native_decide`,
no Mathlib.
-/

import Structural33Gap
import Structural34Q1

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace Structural35A3B

open Structural29 Structural30 Structural31 Structural32
open Structural33Pot Structural34Q1 Structural33Gap

/-! ## 1. The boundary state set and the symbolic potential -/

/-- The reachable `(level above floor, heading)` states of the level walk at the
boundary depth `H = 5*b - 1` for weights `(p, q) = (3*b, b)`.

This is the exact reachable set from the top-east state `(5b-1, E)`; in
particular it is a genuine four-state cycle, one state per heading. -/
def S35 (b L : Int) (d : Direction) : Prop :=
  match d with
  | .east => L = 5 * b - 1
  | .north => L = 2 * b - 1
  | .west => L = b - 1
  | .south => L = 4 * b - 1

/-- The symbolic boundary potential `phi(b)` at depth `5*b - 1`.  It is constant
on `L` because the four-state cycle is an orbit of the level walk; only the
heading matters. -/
def phi35 (b L : Int) (d : Direction) : Point :=
  match d with
  | .east => (0, 0)
  | .north => (-1, 0)
  | .west => (-1, -1)
  | .south => (0, -1)

/-- The level walk at the boundary is level-neutral for the drift `(b,-3b)`. -/
theorem lvl_three_b_neg (b : Int) : lvl (3 * b) b (b, -(3 * b)) = 0 := by
  simp only [lvl]
  rw [Int.mul_neg, Int.mul_comm b (3 * b)]
  omega

/-- The four legal white steps of the boundary cycle (`S, W, N, E`) have zero
total point displacement.  This is exactly what makes the boundary potential
`phi35` single-valued (well defined) around the cycle. -/
theorem cycle35_closes (z : Point) :
    move (move (move (move z .south) .west) .north) .east = z :=
  move_SWNE z

/-! ## 2. The four white transitions and the four illegal black moves

A white read turns right:
`E -> S` (level `-b`), `S -> W` (level `-3b`), `W -> N` (level `+b`),
`N -> E` (level `+3b`).  A black read turns left and always leaves the window
`[0, 5b-1]`:
`E -> N` (`+b`, above the top), `S -> E` (`+3b`, above the top),
`W -> S` (`-b`, below the floor), `N -> W` (`-3b`, below the floor). -/

/-- White at the top-east state: level `5b-1 -> 4b-1`, heading south. -/
theorem trans35_east_white {b L : Int} (hs : S35 b L .east) :
    S35 b (L + -b) .south ∧
      phi35 b (L + -b) .south = addPoint (phi35 b L .east) (u34 .south) := by
  simp only [S35] at hs
  constructor
  · show L + -b = 4 * b - 1
    omega
  · simp [phi35, u34, addPoint]

/-- White at `(4b-1, S)`: level `4b-1 -> b-1`, heading west. -/
theorem trans35_south_white {b L : Int} (hs : S35 b L .south) :
    S35 b (L + -(3 * b)) .west ∧
      phi35 b (L + -(3 * b)) .west =
        addPoint (phi35 b L .south) (u34 .west) := by
  simp only [S35] at hs
  constructor
  · show L + -(3 * b) = b - 1
    omega
  · simp [phi35, u34, addPoint]

/-- White at `(b-1, W)`: level `b-1 -> 2b-1`, heading north. -/
theorem trans35_west_white {b L : Int} (hs : S35 b L .west) :
    S35 b (L + b) .north ∧
      phi35 b (L + b) .north = addPoint (phi35 b L .west) (u34 .north) := by
  simp only [S35] at hs
  constructor
  · show L + b = 2 * b - 1
    omega
  · simp [phi35, u34, addPoint]

/-- White at `(2b-1, N)`: level `2b-1 -> 5b-1`, heading east (cycle closes). -/
theorem trans35_north_white {b L : Int} (hs : S35 b L .north) :
    S35 b (L + 3 * b) .east ∧
      phi35 b (L + 3 * b) .east = addPoint (phi35 b L .north) (u34 .east) := by
  simp only [S35] at hs
  constructor
  · show L + 3 * b = 5 * b - 1
    omega
  · simp [phi35, u34, addPoint]

/-- Black at the top-east state would rise to `6b-1`, above the top `5b-1`. -/
theorem trans35_east_black {b L : Int} (hb : 0 < b) (hs : S35 b L .east)
    (hleg : L + b ≤ 5 * b - 1) : False := by
  simp only [S35] at hs
  omega

/-- Black at `(4b-1, S)` would rise to `7b-1`, above the top. -/
theorem trans35_south_black {b L : Int} (hb : 0 < b) (hs : S35 b L .south)
    (hleg : L + 3 * b ≤ 5 * b - 1) : False := by
  simp only [S35] at hs
  omega

/-- Black at `(b-1, W)` would fall to `-1`, below the floor. -/
theorem trans35_west_black {b L : Int} (hb : 0 < b) (hs : S35 b L .west)
    (hleg : 0 ≤ L + -b) : False := by
  simp only [S35] at hs
  omega

/-- Black at `(2b-1, N)` would fall to `-b-1`, below the floor. -/
theorem trans35_north_black {b L : Int} (hb : 0 < b) (hs : S35 b L .north)
    (hleg : 0 ≤ L + -(3 * b)) : False := by
  simp only [S35] at hs
  omega

/-! ## 3. Closure and the potential recurrence on `S35` -/

/-- **Closure.**  Every legal successor of a boundary state is a boundary state. -/
theorem closure35 {a b : Int} {s : Int × Direction} {c : Bool}
    (hb : 0 < b) (ha : a = 3 * b) (hs : S35 b s.1 s.2)
    (hleg : 0 ≤ (succPQ a b s c).1 ∧ (succPQ a b s c).1 ≤ 5 * b - 1) :
    S35 b (succPQ a b s c).1 (succPQ a b s c).2 := by
  subst a
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      cases c with
      | false =>
          have hsuc : succPQ (3 * b) b (L, .east) false = (L + -b, .south) := rfl
          rw [hsuc]
          exact (trans35_east_white hs).1
      | true =>
          exfalso
          have hsuc : succPQ (3 * b) b (L, .east) true = (L + b, .north) := rfl
          rw [hsuc] at hleg
          exact trans35_east_black hb hs hleg.2
  | south =>
      cases c with
      | false =>
          have hsuc : succPQ (3 * b) b (L, .south) false =
              (L + -(3 * b), .west) := rfl
          rw [hsuc]
          exact (trans35_south_white hs).1
      | true =>
          exfalso
          have hsuc : succPQ (3 * b) b (L, .south) true = (L + 3 * b, .east) := rfl
          rw [hsuc] at hleg
          exact trans35_south_black hb hs hleg.2
  | west =>
      cases c with
      | false =>
          have hsuc : succPQ (3 * b) b (L, .west) false = (L + b, .north) := rfl
          rw [hsuc]
          exact (trans35_west_white hs).1
      | true =>
          exfalso
          have hsuc : succPQ (3 * b) b (L, .west) true = (L + -b, .south) := rfl
          rw [hsuc] at hleg
          exact trans35_west_black hb hs hleg.1
  | north =>
      cases c with
      | false =>
          have hsuc : succPQ (3 * b) b (L, .north) false = (L + 3 * b, .east) := rfl
          rw [hsuc]
          exact (trans35_north_white hs).1
      | true =>
          exfalso
          have hsuc : succPQ (3 * b) b (L, .north) true =
              (L + -(3 * b), .west) := rfl
          rw [hsuc] at hleg
          exact trans35_north_black hb hs hleg.1

/-- **Recurrence.**  On every legal edge of `S35`, the boundary potential
advances by exactly the point displacement `u34` of the new heading. -/
theorem recurrence35 {a b : Int} {s : Int × Direction} {c : Bool}
    (hb : 0 < b) (ha : a = 3 * b) (hs : S35 b s.1 s.2)
    (hleg : 0 ≤ (succPQ a b s c).1 ∧ (succPQ a b s c).1 ≤ 5 * b - 1) :
    phi35 b (succPQ a b s c).1 (succPQ a b s c).2 =
      addPoint (phi35 b s.1 s.2) (u34 (turn c s.2)) := by
  subst a
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      cases c with
      | false =>
          have hsuc : succPQ (3 * b) b (L, .east) false = (L + -b, .south) := rfl
          rw [hsuc]
          exact (trans35_east_white hs).2
      | true =>
          exfalso
          have hsuc : succPQ (3 * b) b (L, .east) true = (L + b, .north) := rfl
          rw [hsuc] at hleg
          exact trans35_east_black hb hs hleg.2
  | south =>
      cases c with
      | false =>
          have hsuc : succPQ (3 * b) b (L, .south) false =
              (L + -(3 * b), .west) := rfl
          rw [hsuc]
          exact (trans35_south_white hs).2
      | true =>
          exfalso
          have hsuc : succPQ (3 * b) b (L, .south) true = (L + 3 * b, .east) := rfl
          rw [hsuc] at hleg
          exact trans35_south_black hb hs hleg.2
  | west =>
      cases c with
      | false =>
          have hsuc : succPQ (3 * b) b (L, .west) false = (L + b, .north) := rfl
          rw [hsuc]
          exact (trans35_west_white hs).2
      | true =>
          exfalso
          have hsuc : succPQ (3 * b) b (L, .west) true = (L + -b, .south) := rfl
          rw [hsuc] at hleg
          exact trans35_west_black hb hs hleg.1
  | north =>
      cases c with
      | false =>
          have hsuc : succPQ (3 * b) b (L, .north) false = (L + 3 * b, .east) := rfl
          rw [hsuc]
          exact (trans35_north_white hs).2
      | true =>
          exfalso
          have hsuc : succPQ (3 * b) b (L, .north) true =
              (L + -(3 * b), .west) := rfl
          rw [hsuc] at hleg
          exact trans35_north_black hb hs hleg.1

/-! ## 4. Bridge to the real trajectory: depth `5b-1` is impossible -/

/-- **No drift at the boundary depth.**  A trajectory of drift `(b,-a)` with
`a = 3b`, whose level window has top `M` and depth `a + 2b - 1 = 5b - 1`, cannot
exist.

The top-east phase is at level-above-floor `5b-1`, so by `closure35` every phase
stays in the four-state set `S35`; by `recurrence35` the symbolic potential
`phi35 b` telescopes along the trajectory, and Round 33's generic
`no_drift_of_potential` forces the drift to vanish, contradicting `0 < b`. -/
theorem no_drift_a3b_of_depth {a b : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (hb : 0 < b) (ha : a = 3 * b)
    (hper : wordTrace w (n0 + P) =
        (addPoint (b, -a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a b (wordPos w n0) = M)
    (hmax : ∀ m, lvl a b (wordPos w m) ≤ M)
    (hmin : ∀ m, M - (a + 2 * b - 1) ≤ lvl a b (wordPos w m)) :
    False := by
  subst a
  have hmin5 : ∀ m, M - (5 * b - 1) ≤ lvl (3 * b) b (wordPos w m) := by
    intro m
    have := hmin m
    omega
  -- every phase stays in the four-state boundary set
  have hmem : ∀ n, S35 b (sigmaPQ (3 * b) b (5 * b - 1) w M n0 n).1
      (sigmaPQ (3 * b) b (5 * b - 1) w M n0 n).2 := by
    intro n
    induction n with
    | zero =>
        dsimp [sigmaPQ]
        rw [hlev0, hdir0]
        have hH : M - (M - (5 * b - 1)) = 5 * b - 1 := by omega
        rw [hH]
        exact rfl
    | succ n ih =>
        have hσ := sigmaPQ_succ (3 * b) b (5 * b - 1) w M n0 n
        rw [hσ]
        exact closure35 (a := 3 * b) (b := b) hb rfl ih
          (by
            rw [← hσ]
            dsimp [sigmaPQ]
            constructor
            · have := hmin5 (n0 + (n + 1))
              omega
            · have := hmax (n0 + (n + 1))
              omega)
  -- the potential recurrence along the trajectory
  have hstep : ∀ n,
      phi35 b (sigmaPQ (3 * b) b (5 * b - 1) w M n0 (n + 1)).1
          (sigmaPQ (3 * b) b (5 * b - 1) w M n0 (n + 1)).2 =
        addPoint (phi35 b (sigmaPQ (3 * b) b (5 * b - 1) w M n0 n).1
            (sigmaPQ (3 * b) b (5 * b - 1) w M n0 n).2)
          (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaPQ_succ (3 * b) b (5 * b - 1) w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n))
          (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence35 (a := 3 * b) (b := b) hb rfl (hmem n)
      (by
        rw [← hσ]
        dsimp [sigmaPQ]
        constructor
        · have := hmin5 (n0 + (n + 1))
          omega
        · have := hmax (n0 + (n + 1))
          omega)
    rw [hrec]
    apply congrArg
      (fun t => addPoint (phi35 b (sigmaPQ (3 * b) b (5 * b - 1) w M n0 n).1
        (sigmaPQ (3 * b) b (5 * b - 1) w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u34 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u]
    simpa [sigmaPQ] using hdisp.symm
  -- periodicity of the state in `(level above floor, heading)`
  have hperσ : sigmaPQ (3 * b) b (5 * b - 1) w M n0 P =
      sigmaPQ (3 * b) b (5 * b - 1) w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (b, -(3 * b)) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdirP : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      have := congrArg (fun t : Point × Direction => t.2) hper
      simpa using this
    dsimp [sigmaPQ]
    apply Prod.ext
    · rw [hpos, lvl_addPoint, lvl_three_b_neg]
      simp
    · exact hdirP
  -- the drift itself
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (b, -(3 * b)) := by
    have hpos : wordPos w (n0 + P) = addPoint (b, -(3 * b)) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0)
    (σ := fun n => sigmaPQ (3 * b) b (5 * b - 1) w M n0 n)
    (Φ := fun L d => phi35 b L d) (P := P) (w := w) (v := (b, -(3 * b)))
    hperσ hdrift
    (by
      intro hh
      have := congrArg Prod.fst hh
      omega)
    hstep

/-! ## 5. The sharp boundary depth bound -/

/-- **Sharp boundary depth bound `a + 2b <= H` at `a = 3b`.**  For every `b > 0`,
every `ConsistentWord` of drift `(b,-a)` with `a = 3b` has level depth at least
`a + 2b = 5b`.  (Round 30 already gave `a + 2b <= H` in Case II; this file's
content is that the boundary `a = 3b` is *not* an exception to sharpness, so the
whole Case II range `2b < a` has the uniform lower bound `a + 2b`.) -/
theorem a3b_depth_bound {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (ha : a = 3 * b)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (b, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a b (wordPos (repeatWord P w) m)) :
    a + 2 * b ≤ H := by
  by_cases hlt : H < a + 2 * b
  · exfalso
    have hHle : H ≤ a + 2 * b - 1 := by omega
    have hba : b < a := by omega
    obtain ⟨n0, -, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := a) (b := b) (P := P) (w := w) (M := M)
        hb hba h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hmin : ∀ m, M - (a + 2 * b - 1) ≤ lvl a b (wordPos w' m) := by
      intro m
      dsimp [w']
      have := hH m
      omega
    have hper : wordTrace w' (n0 + P) =
        (addPoint (b, -a) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_a3b_of_depth (a := a) (b := b) (P := P) (w := w') (M := M)
      (n0 := n0) hb ha hper hdir0 hlev0 hmax hmin
  · omega

/-! ## 6. The unified zero-exception Case II theorem -/

/-- **Case II, unified, no exception.**  For all `0 < b` and `2b < a`, every
`ConsistentWord` of oblique drift `(b,-a)` has level depth at least `a + 2b`.

This is the complete Case II lower bound: `2b < a < 3b` and `3b < a` come from
Round 33/32, and the previously exceptional boundary `a = 3b` is the content of
Section 5.  At `a = 3b` the bound is sharp: depth `a + 2b = 5b` is geometrically
attained (the six-step closed walk with displacement `(b,-a)/b`), so no
`a + 2b + 1` can hold there. -/
theorem oblique_drift_level_gap_caseII_unified {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (h2 : 2 * b < a)
    (h : ConsistentWord P w)
    (hdrift : wordDrift P w = (b, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a b (wordPos (repeatWord P w) m)) :
    a + 2 * b ≤ H := by
  have hba : b < a := by omega
  by_cases h3 : a = 3 * b
  · exact a3b_depth_bound (a := a) (b := b) hb h3 h hdrift hMex hmaxP hH
  · have hgap := oblique_drift_level_gap_caseII_all (a := a) (b := b) (P := P) (w := w)
      hb hba h2 h3 h hdrift hMex hmaxP hH
    omega

/-- **Case II, unified, strict form.**  For all `0 < b` and `2b < a` with
`a != 3b`, the depth is at least `a + 2b + 1`.  This is Round 33's theorem,
restated here so that Sections 6 and 6' together form a complete, zero-exception
description of Case II. -/
theorem oblique_drift_level_gap_caseII_unified_gap {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (h2 : 2 * b < a) (hne : a ≠ 3 * b)
    (h : ConsistentWord P w)
    (hdrift : wordDrift P w = (b, -a))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl a b (wordPos (repeatWord P w) m)) :
    a + 2 * b + 1 ≤ H := by
  have hba : b < a := by omega
  exact oblique_drift_level_gap_caseII_all (a := a) (b := b) (P := P) (w := w)
    hb hba h2 hne h hdrift hMex hmaxP hH

/-- **Boundary spread form.**  A `ConsistentWord` of drift `(b,-a)` with
`a = 3b` and `b > 0` has two phases of one period whose levels differ by at
least `a + 2b = 5b`.  No depth parameter appears. -/
theorem a3b_level_spread {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (ha : a = 3 * b)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (b, -a)) :
    ∃ i j : Nat, i < P ∧ j < P ∧
      a + 2 * b ≤ lvl a b (wordPos w i) - lvl a b (wordPos w j) := by
  have hP : 0 < P := lvl_consistentWord_pos h
  have hdP : (wordTrace w P).2 = .north := h.1
  have hlvlv : lvl a b (b, -a) = 0 := by
    simp only [lvl]
    rw [Int.mul_neg, Int.mul_comm b a]
    omega
  have hlvlvw : lvl a b (wordDrift P w) = 0 := by rw [hdrift]; exact hlvlv
  obtain ⟨i, hiP, himax⟩ := exists_argmax_range P hP (fun k => lvl a b (wordPos w k))
  obtain ⟨j, hjP, hjmin⟩ := exists_argmax_range P hP (fun k => -lvl a b (wordPos w k))
  have hminP : ∀ k, k < P → lvl a b (wordPos w j) ≤ lvl a b (wordPos w k) := by
    intro k hk
    have h1 := hjmin k hk
    omega
  have hMex : ∃ m, m < P ∧ lvl a b (wordPos w m) = lvl a b (wordPos w i) :=
    ⟨i, hiP, rfl⟩
  have hmaxP : ∀ k, k < P → lvl a b (wordPos w k) ≤ lvl a b (wordPos w i) := himax
  have hH : ∀ m, lvl a b (wordPos w i) -
        (lvl a b (wordPos w i) - lvl a b (wordPos w j)) ≤
      lvl a b (wordPos (repeatWord P w) m) := by
    intro m
    rw [lvl_repeatWord_mod (p := a) (q := b) hdP hlvlvw m]
    have hmP : m % P < P := Nat.mod_lt _ hP
    have hpos : wordPos (repeatWord P w) (m % P) = wordPos w (m % P) :=
      congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hmP))
    rw [hpos]
    have h1 := hminP (m % P) hmP
    omega
  have hgap := a3b_depth_bound (a := a) (b := b) (P := P) (w := w)
    hb ha h hdrift hMex hmaxP hH
  exact ⟨i, j, hiP, hjP, hgap⟩

/-- **Unified spread form (no depth parameter).**  For all `0 < b` and
`2b < a`, a `ConsistentWord` of oblique drift `(b,-a)` has two phases of one
period whose levels differ by at least `a + 2b`. -/
theorem oblique_drift_spread_caseII_unified {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 0 < b) (h2 : 2 * b < a)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (b, -a)) :
    ∃ i j : Nat, i < P ∧ j < P ∧
      a + 2 * b ≤ lvl a b (wordPos w i) - lvl a b (wordPos w j) := by
  have hP : 0 < P := lvl_consistentWord_pos h
  have hdP : (wordTrace w P).2 = .north := h.1
  have hlvlv : lvl a b (b, -a) = 0 := by
    simp only [lvl]
    rw [Int.mul_neg, Int.mul_comm b a]
    omega
  have hlvlvw : lvl a b (wordDrift P w) = 0 := by rw [hdrift]; exact hlvlv
  obtain ⟨i, hiP, himax⟩ := exists_argmax_range P hP (fun k => lvl a b (wordPos w k))
  obtain ⟨j, hjP, hjmin⟩ := exists_argmax_range P hP (fun k => -lvl a b (wordPos w k))
  have hminP : ∀ k, k < P → lvl a b (wordPos w j) ≤ lvl a b (wordPos w k) := by
    intro k hk
    have h1 := hjmin k hk
    omega
  have hMex : ∃ m, m < P ∧ lvl a b (wordPos w m) = lvl a b (wordPos w i) :=
    ⟨i, hiP, rfl⟩
  have hmaxP : ∀ k, k < P → lvl a b (wordPos w k) ≤ lvl a b (wordPos w i) := himax
  have hH : ∀ m, lvl a b (wordPos w i) -
        (lvl a b (wordPos w i) - lvl a b (wordPos w j)) ≤
      lvl a b (wordPos (repeatWord P w) m) := by
    intro m
    rw [lvl_repeatWord_mod (p := a) (q := b) hdP hlvlvw m]
    have hmP : m % P < P := Nat.mod_lt _ hP
    have hpos : wordPos (repeatWord P w) (m % P) = wordPos w (m % P) :=
      congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hmP))
    rw [hpos]
    have h1 := hminP (m % P) hmP
    omega
  have hgap := oblique_drift_level_gap_caseII_unified (a := a) (b := b) (P := P) (w := w)
    hb h2 h hdrift hMex hmaxP hH
  exact ⟨i, j, hiP, hjP, hgap⟩

/-! ## 7. Instances -/

/-- Instance `(1,-3)` (`a = 3`, `b = 1`, boundary `a = 3b`): depth at least
`a + 2b = 5`.  Depth `4` was already excluded by Round 30; this records it in
the exact boundary form. -/
theorem one_three_depth_five {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (1, -3))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 3 1 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 3 1 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 3 1 (wordPos (repeatWord P w) m)) :
    5 ≤ H := by
  have hmain := a3b_depth_bound (a := 3) (b := 1) (P := P) (w := w)
    (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- Instance `(2,-6)` (`a = 6`, `b = 2`, boundary `a = 3b`): depth at least
`a + 2b = 10`. -/
theorem two_six_depth_ten {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (2, -6))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 6 2 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 6 2 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 6 2 (wordPos (repeatWord P w) m)) :
    10 ≤ H := by
  have hmain := a3b_depth_bound (a := 6) (b := 2) (P := P) (w := w)
    (by decide) (by decide) h hdrift hMex hmaxP hH
  omega

/-- Spread instance `(1,-3)`: some two phases of one period differ in level by
at least `5`. -/
theorem one_three_level_spread {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (1, -3)) :
    ∃ i j : Nat, i < P ∧ j < P ∧
      5 ≤ lvl 3 1 (wordPos w i) - lvl 3 1 (wordPos w j) := by
  obtain ⟨i, j, hi, hj, hgap⟩ :=
    a3b_level_spread (a := 3) (b := 1) (P := P) (w := w)
      (by decide) (by decide) h hdrift
  exact ⟨i, j, hi, hj, by omega⟩

end Structural35A3B
end LangtonsAnt
