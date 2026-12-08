/-
Structural33Pot.lean -- Round 33 pure-kernel results for research track D.

Mission (Round 32 handoff, main line): formalise the **potential-function
method** on the reachable state graph of the level walk, and use it to push the
Case-II depth bound strictly beyond `a + 2b + 1`.

The abstract level walk (Round 31/32 model).  A state is `(L, d)` with
`L` = level *above the window floor* and `d` a heading.  A colour `c` sends
`(L, d)` to `(L + lam d', d')` where `d' = turn c d`, with displacement
`u d'`.  The edge is *legal* iff the new level stays in `[0, H]`.

If a function `Phi : Int -> Direction -> Point` satisfies, on every legal edge
of the reachable graph, `Phi(s') = Phi(s) + u d'`, then every closed walk in
that graph has point displacement `0`.  The real periodic trajectory is a
closed walk of this graph (its level and direction are `P`-periodic), so its
drift would have to vanish.  This is the **generic potential lemma** below
(Section 2), stated `P`-free and for an arbitrary periodic `sigma : Nat ->
Int × Direction`.

Section 3 instantiates the method for the flag instance `(1,-4)` (`a = 4`,
`b = 1`): at depth `H = 7` the reachable graph has 10 states, on which an
explicit potential `phi33` is extracted by the Round 33 probe
`r33_pot_probe.py`.  Together with the Round 30 / 32 bounds this gives the
tight depth `H >= 8` for `(1,-4)` (Round 32 only gave `H >= 7`).

Everything below is pure kernel: no `sorry`, no `axiom`, no `native_decide`,
no Mathlib.  All finite table checks use `decide` (kernel reduction), exactly
as in Structural32.
-/

import Structural32

set_option linter.unusedVariables false

namespace LangtonsAnt
namespace Structural33Pot

open Structural29 Structural30 Structural31 Structural32

/-! ## 1. Point arithmetic helpers -/

/-- `(a - b) + (c - a) = c - b`. -/
theorem subPoint_telescope (a b c : Point) :
    addPoint (subPoint a b) (subPoint c a) = subPoint c b := by
  apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega

theorem subPoint_self (a : Point) : subPoint a a = (0, 0) := by
  apply Prod.ext <;> simp only [subPoint] <;> omega

/-- If `x = x + y` as points then `y = (0,0)`. -/
theorem subPoint_eq_zero_of_eq_addPoint (x y : Point) (h : x = addPoint x y) :
    y = (0, 0) := by
  apply Prod.ext
  · have := congrArg Prod.fst h
    simp only [addPoint] at this
    omega
  · have := congrArg Prod.snd h
    simp only [addPoint] at this
    omega

/-! ## 2. The generic potential lemma -/

/-- **Generic potential-function contradiction.**  If `sigma : Nat -> Int × Direction`
is `P`-periodic (`sigma P = sigma 0`), and `Phi` satisfies the recurrence
`Phi (sigma (n+1)) = Phi (sigma n) + (pos (n+1) - pos n)` along the trajectory
for all `n` (measured from phase `n0`), then the displacement of the trajectory
over one period must be `(0,0)`.

Proof.  By induction, `Phi (sigma n) = Phi (sigma 0) + (pos (n0+n) - pos n0)`
for every `n` (the displacements telescope).  At `n = P`, periodicity of `sigma`
forces the right-hand displacement to vanish. -/
theorem no_drift_of_potential {P : Nat} {w : Nat → Bool} {n0 : Nat}
    {σ : Nat → Int × Direction} {Φ : Int → Direction → Point} {v : Point}
    (hperσ : σ P = σ 0)
    (hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = v)
    (hne : v ≠ (0, 0))
    (hstep : ∀ n, Φ (σ (n + 1)).1 (σ (n + 1)).2 =
        addPoint (Φ (σ n).1 (σ n).2)
          (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)))) :
    False := by
  have hmain : ∀ n, Φ (σ n).1 (σ n).2 =
      addPoint (Φ (σ 0).1 (σ 0).2) (subPoint (wordPos w (n0 + n)) (wordPos w n0)) := by
    intro n
    induction n with
    | zero =>
        simp only [Nat.add_zero]
        rw [subPoint_self, addPoint_zero]
    | succ n ih =>
        rw [hstep, ih, addPoint_assoc]
        exact congrArg (fun t => addPoint (Φ (σ 0).1 (σ 0).2) t)
          (subPoint_telescope (wordPos w (n0 + n)) (wordPos w n0) (wordPos w (n0 + n + 1)))
  have hm := hmain P
  have hPhiEq : Φ (σ P).1 (σ P).2 = Φ (σ 0).1 (σ 0).2 := by rw [hperσ]
  rw [hPhiEq] at hm
  have hsub0 : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (0, 0) :=
    subPoint_eq_zero_of_eq_addPoint (Φ (σ 0).1 (σ 0).2)
      (subPoint (wordPos w (n0 + P)) (wordPos w n0)) hm
  have hv0 : v = (0, 0) := by
    rw [← hdrift]
    exact hsub0
  exact hne hv0

/-! ## 3. Instance `(1,-4)` (`p = 4`, `q = 1`): tight depth `8` -/

/-- Level change of the level walk for `p = 4`, `q = 1`. -/
def lam33 (d : Direction) : Int :=
  match d with
  | .east => 4 | .north => 1 | .west => -4 | .south => -1

/-- Point displacement of one step in direction `d`. -/
def u33 (d : Direction) : Point :=
  match d with
  | .east => (1, 0) | .north => (0, 1) | .west => (-1, 0) | .south => (0, -1)

/-- Abstract successor in the level-walk graph (`p = 4`, `q = 1`). -/
def succ33 (s : Int × Direction) (c : Bool) : Int × Direction :=
  (s.1 + lam33 (turn c s.2), turn c s.2)

/-- The 10 reachable states at depth `H = 7`, extracted by `r33_pot_probe.py`. -/
def S33 : List (Int × Direction) :=
  [(7, .east), (6, .south), (2, .west), (3, .north), (1, .south),
   (5, .east), (4, .south), (6, .north), (0, .west), (1, .north)]

/-- The potential `Phi : Int -> Direction -> Point` at depth `H = 7`. -/
def phi33 (L : Int) (d : Direction) : Point :=
  match d with
  | .east => if L = 7 then (0, 0) else if L = 5 then (0, -2) else (0, 0)
  | .north => if L = 3 then (-1, 0) else if L = 6 then (0, -1)
      else if L = 1 then (-1, -2) else (0, 0)
  | .west => if L = 2 then (-1, -1) else if L = 0 then (-1, -3) else (0, 0)
  | .south => if L = 6 then (0, -1) else if L = 1 then (-1, -2)
      else if L = 4 then (0, -3) else (0, 0)

/-- Finite check: `S33` is closed under legal successors. -/
def closure33Check (c : Bool) : Bool :=
  S33.all (fun s =>
    decide (¬ (0 ≤ (succ33 s c).1 ∧ (succ33 s c).1 ≤ 7))
      || decide (succ33 s c ∈ S33))

/-- Finite check: `phi33` satisfies the recurrence on every legal edge. -/
def recurrence33Check (c : Bool) : Bool :=
  S33.all (fun s =>
    decide (¬ (0 ≤ (succ33 s c).1 ∧ (succ33 s c).1 ≤ 7))
      || decide (phi33 (succ33 s c).1 (succ33 s c).2 =
          addPoint (phi33 s.1 s.2) (u33 (turn c s.2))))

theorem closure33Check_false : closure33Check false = true := by decide
theorem closure33Check_true : closure33Check true = true := by decide
theorem recurrence33Check_false : recurrence33Check false = true := by decide
theorem recurrence33Check_true : recurrence33Check true = true := by decide

/-- `(7, .east)` is in `S33`. -/
theorem start33_mem : (7, .east) ∈ S33 := by decide

/-- **Closure**: every legal successor of a state in `S33` is again in `S33`. -/
theorem closure33 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S33) (hleg : 0 ≤ (succ33 s c).1 ∧ (succ33 s c).1 ≤ 7) :
    succ33 s c ∈ S33 := by
  cases c with
  | false =>
      have hall := (List.all_eq_true.mp closure33Check_false) s hs
      simp only [Bool.or_eq_true] at hall
      rcases hall with hneg | hmem
      · have hneg' : ¬ (0 ≤ (succ33 s false).1 ∧ (succ33 s false).1 ≤ 7) :=
          of_decide_eq_true hneg
        exact False.elim (hneg' hleg)
      · exact of_decide_eq_true hmem
  | true =>
      have hall := (List.all_eq_true.mp closure33Check_true) s hs
      simp only [Bool.or_eq_true] at hall
      rcases hall with hneg | hmem
      · have hneg' : ¬ (0 ≤ (succ33 s true).1 ∧ (succ33 s true).1 ≤ 7) :=
          of_decide_eq_true hneg
        exact False.elim (hneg' hleg)
      · exact of_decide_eq_true hmem

/-- **Recurrence**: on every legal edge of `S33`, `phi33` advances by the
point displacement `u33`. -/
theorem recurrence33 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S33) (hleg : 0 ≤ (succ33 s c).1 ∧ (succ33 s c).1 ≤ 7) :
    phi33 (succ33 s c).1 (succ33 s c).2 =
      addPoint (phi33 s.1 s.2) (u33 (turn c s.2)) := by
  cases c with
  | false =>
      have hall := (List.all_eq_true.mp recurrence33Check_false) s hs
      simp only [Bool.or_eq_true] at hall
      rcases hall with hneg | hmem
      · have hneg' : ¬ (0 ≤ (succ33 s false).1 ∧ (succ33 s false).1 ≤ 7) :=
          of_decide_eq_true hneg
        exact False.elim (hneg' hleg)
      · exact of_decide_eq_true hmem
  | true =>
      have hall := (List.all_eq_true.mp recurrence33Check_true) s hs
      simp only [Bool.or_eq_true] at hall
      rcases hall with hneg | hmem
      · have hneg' : ¬ (0 ≤ (succ33 s true).1 ∧ (succ33 s true).1 ≤ 7) :=
          of_decide_eq_true hneg
        exact False.elim (hneg' hleg)
      · exact of_decide_eq_true hmem

/-- The level function for `p = 4, q = 1` respects the abstract level change. -/
theorem lvl4_move (p : Point) (d : Direction) :
    lvl 4 1 (move p d) = lvl 4 1 p + lam33 d := by
  cases d <;> simp only [lam33, lvl, move] <;> omega

/-- One step moves the ant by exactly the displacement `u33`. -/
theorem subPoint_move_u33 (p : Point) (d : Direction) :
    subPoint (move p d) p = u33 d := by
  cases d <;> apply Prod.ext <;> simp only [u33, move, subPoint] <;> omega

/-- The trajectory state, at phase `n0 + n`, expressed in level-above-floor
coordinates for the depth-7 window `[M - 7, M]`. -/
def sigma33 (w : Nat → Bool) (M : Int) (n0 n : Nat) : Int × Direction :=
  (lvl 4 1 (wordPos w (n0 + n)) - (M - 7), (wordTrace w (n0 + n)).2)

/-- The abstract successor coincides with the real step. -/
theorem sigma33_succ (w : Nat → Bool) (M : Int) (n0 n : Nat) :
    sigma33 w M n0 (n + 1) = succ33 (sigma33 w M n0 n) (w (n0 + n)) := by
  unfold sigma33 succ33
  have harg : n0 + (n + 1) = n0 + n + 1 := by omega
  rw [harg]
  have hpos : wordPos w (n0 + n + 1) =
      move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
  have hdir : (wordTrace w (n0 + n + 1)).2 =
      turn (w (n0 + n)) ((wordTrace w (n0 + n)).2) := rfl
  apply Prod.ext
  · rw [hpos, lvl4_move]
    dsimp
    omega
  · simpa using hdir

/-- **Main instance: depth `7` is impossible for `(1,-4)`.** -/
theorem no_drift_one_four_of_depth_seven {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (hper : wordTrace w (n0 + P) =
        (addPoint (1, -4) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl 4 1 (wordPos w n0) = M)
    (hmax : ∀ m, lvl 4 1 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - 7 ≤ lvl 4 1 (wordPos w m)) :
    False := by
  have hmem : ∀ n, sigma33 w M n0 n ∈ S33 := by
    intro n
    induction n with
    | zero =>
        dsimp [sigma33]
        rw [hlev0, hdir0]
        have h7 : M - (M - 7) = 7 := by omega
        rw [h7]
        decide
    | succ n ih =>
        have hσ := sigma33_succ w M n0 n
        rw [hσ]
        exact closure33 (s := sigma33 w M n0 n) (c := w (n0 + n)) ih
          (by
            rw [← hσ]
            dsimp [sigma33]
            constructor
            · have := hmin (n0 + (n + 1))
              omega
            · have := hmax (n0 + (n + 1))
              omega)
  have hstep : ∀ n, phi33 (sigma33 w M n0 (n + 1)).1 (sigma33 w M n0 (n + 1)).2 =
      addPoint (phi33 (sigma33 w M n0 n).1 (sigma33 w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigma33_succ w M n0 n
    rw [hσ]
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hrec := recurrence33 (s := sigma33 w M n0 n) (c := w (n0 + n)) (hmem n)
      (by
        rw [← hσ]
        dsimp [sigma33]
        constructor
        · have := hmin (n0 + (n + 1))
          omega
        · have := hmax (n0 + (n + 1))
          omega)
    rw [hrec]
    apply congrArg (fun t => addPoint (phi33 (sigma33 w M n0 n).1 (sigma33 w M n0 n).2) t)
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u33 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u33]
    simpa [sigma33] using hdisp.symm
  have hperσ : sigma33 w M n0 P = sigma33 w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (1, -4) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir0 := congrArg (fun t : Point × Direction => t.2) hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      simpa using hdir0
    dsimp [sigma33]
    apply Prod.ext
    · rw [hpos]
      have hlvl : lvl 4 1 (addPoint (1, -4) (wordPos w n0)) = lvl 4 1 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      rw [hlvl]
    · exact hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (1, -4) := by
    have hpos : wordPos w (n0 + P) = addPoint (1, -4) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigma33 w M n0 n)
    (Φ := phi33) (P := P) (w := w) (v := (1, -4))
    hperσ hdrift (by decide) hstep

/-- **Tight depth bound for `(1,-4)`:** every `ConsistentWord` of drift `(1,-4)`
has level depth at least `8` (Round 32 gave `7`). -/
theorem one_four_depth_eight {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (1, -4))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 4 1 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 4 1 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 4 1 (wordPos (repeatWord P w) m)) :
    8 ≤ H := by
  have h7 : 7 ≤ H := one_four_depth_seven (P := P) (w := w) h hdrift hMex hmaxP hH
  by_cases hlt : H < 8
  · exfalso
    have hEq : H = 7 := by omega
    obtain ⟨n0, hn0pos, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := 4) (b := 1) (P := P) (w := w) (M := M)
        (by decide) (by decide) h hdrift hMex hmaxP
    let w' := repeatWord P w
    have hmin7 : ∀ m, M - 7 ≤ lvl 4 1 (wordPos w' m) := by
      intro m
      have := hH m
      rw [hEq] at this
      exact this
    have hper : wordTrace w' (n0 + P) =
        (addPoint (1, -4) (wordPos w' n0), (wordTrace w' n0).2) := by
      have := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at this
      exact this
    exact no_drift_one_four_of_depth_seven (P := P) (w := w') (M := M) (n0 := n0)
      hper hdir0 hlev0 hmax hmin7
  · omega

end Structural33Pot
end LangtonsAnt
