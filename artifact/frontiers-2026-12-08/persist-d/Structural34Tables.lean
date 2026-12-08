/-
Structural34Tables.lean -- Round 34 pure-kernel results for research track D.

Mission (Round 33 handoff, Front D): **tight finite-table potential bounds** for
the remaining Table 32.5 benchmark drifts

    (1,-5)   ->  H >= 9
    (2,-5)   ->  H >= 10
    (2,-7)   ->  H >= 15
    (3,-8)   ->  H >= 16
    (3,-10)  ->  H >= 22

Method.  This is the Round 33 potential-function method
(`Structural33Pot.no_drift_of_potential`) applied at the *boundary* depth
`F = bound - 1`.  For `p = a`, `q = b` (drift `(b,-a)`) the abstract level walk
is a state graph on `(L,d)` with `L` the level above the window floor,
`lam(E)=p, lam(N)=q, lam(W)=-p, lam(S)=-q` and point displacement
`u(E)=(1,0), u(N)=(0,1), u(W)=(-1,0), u(S)=(0,-1)`; a finite table `phi`
satisfying `phi(s') = phi(s) + u(d')` on every legal edge forces every closed
walk of the graph to have zero displacement, hence forbids a nonzero drift.

The tables (`S51, S52, S72, S83, S103`, with the matching potentials
`phi51, phi52, phi72, phi83, phi103`) were extracted by `r34_tables_probe.py`
as the forward-reachable state set of the level walk at depth `F`, on which the
spanning-tree potential is verified to be consistent (`H_graph = bound` exactly
for all five drifts; one deeper and the graph carries a nonzero cycle).

Sharpening of Round 33.  `Structural33Pot` fixed the window floor at `M - 7`
and needed the prior bound `H >= 7` to reduce to the single case `H = 7`.  Here
the floor is fixed at `M - F` while the actual depth is any `H <= F`: the
trajectory then lives at levels in `[F - H, F] ⊆ [0, F]` of the *same* graph, so
one table at the boundary rules out **every** depth `H <= F` at once (this is
`rangeG` + `H <= F`).  No weaker prior bound is used, so each instance below is
self-contained.

Everything is pure kernel: no `sorry`, no `axiom`, no `native_decide`, no
Mathlib; all finite tables are checked by `decide`.
-/

import Structural33Pot

set_option linter.unusedVariables false

namespace LangtonsAnt
namespace Structural34Tables

open Structural29 Structural30 Structural31 Structural32
open Structural33Pot

/-! ## 0. Generic table machinery -/

/-- Level change of the level walk: `p` when moving east, `q` north. -/
def lamG (p q : Int) : Direction → Int
  | .east => p
  | .north => q
  | .west => -p
  | .south => -q

/-- Abstract successor in the level-walk graph. -/
def succG (p q : Int) (s : Int × Direction) (c : Bool) : Int × Direction :=
  (s.1 + lamG p q (turn c s.2), turn c s.2)

/-- One step of the level walk raises the level by exactly `lamG p q`. -/
theorem lvl_move_lamG (p q : Int) (x : Point) (d : Direction) :
    lvl p q (move x d) = lvl p q x + lamG p q d := by
  cases d with
  | east => exact lvl_move_east p q x
  | north => exact lvl_move_north p q x
  | west =>
      have h := lvl_move_west p q x
      simp only [lamG] at *
      omega
  | south =>
      have h := lvl_move_south p q x
      simp only [lamG] at *
      omega

/-- The trajectory state at phase `n0 + n`, expressed in level-above-floor
coordinates for the fixed window `[M - F, M]`.  `F` need not be the actual
depth: any depth `H <= F` is handled by `rangeG`. -/
def sigmaG (p q F : Int) (w : Nat → Bool) (M : Int) (n0 n : Nat) : Int × Direction :=
  (lvl p q (wordPos w (n0 + n)) - (M - F), (wordTrace w (n0 + n)).2)

/-- The abstract successor coincides with the real step (the floor offset `F`
cancels). -/
theorem sigmaG_succ (p q F : Int) (w : Nat → Bool) (M : Int) (n0 n : Nat) :
    sigmaG p q F w M n0 (n + 1) = succG p q (sigmaG p q F w M n0 n) (w (n0 + n)) := by
  unfold sigmaG succG
  have harg : n0 + (n + 1) = n0 + n + 1 := by omega
  rw [harg]
  have hpos : wordPos w (n0 + n + 1) =
      move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
  have hdir : (wordTrace w (n0 + n + 1)).2 =
      turn (w (n0 + n)) ((wordTrace w (n0 + n)).2) := rfl
  apply Prod.ext
  · rw [hpos, lvl_move_lamG]
    dsimp
    omega
  · simpa using hdir

/-- Phase `0` of `sigmaG` is the top-east phase `(F, .east)`. -/
theorem sigmaG_zero {p q F : Int} {w : Nat → Bool} {M : Int} {n0 : Nat}
    (hlev0 : lvl p q (wordPos w n0) = M) (hdir0 : (wordTrace w n0).2 = .east) :
    sigmaG p q F w M n0 0 = (F, .east) := by
  apply Prod.ext
  · dsimp [sigmaG]
    rw [hlev0]
    omega
  · dsimp [sigmaG]
    rw [hdir0]

/-- Level range of `sigmaG` for any actual depth `H <= F`. -/
theorem rangeG {p q F H : Int} {w : Nat → Bool} {M : Int}
    (hmax : ∀ m, lvl p q (wordPos w m) ≤ M)
    (hmin : ∀ m, M - H ≤ lvl p q (wordPos w m))
    (hHle : H ≤ F) (m : Nat) :
    0 ≤ lvl p q (wordPos w m) - (M - F) ∧ lvl p q (wordPos w m) - (M - F) ≤ F := by
  have h1 := hmin m
  have h2 := hmax m
  constructor <;> omega

/-- Finite check: `S` is closed under every successor whose level stays in
`[0, F]`. -/
def closedCheck (p q F : Int) (S : List (Int × Direction)) : Bool :=
  [false, true].all (fun c => S.all (fun s =>
    decide (¬ (0 ≤ (succG p q s c).1 ∧ (succG p q s c).1 ≤ F))
      || decide (succG p q s c ∈ S)))

/-- Finite check: `phi` satisfies the recurrence on every edge of `S` whose
level stays in `[0, F]`. -/
def potCheck (p q F : Int) (S : List (Int × Direction))
    (phi : Int → Direction → Point) : Bool :=
  [false, true].all (fun c => S.all (fun s =>
    decide (¬ (0 ≤ (succG p q s c).1 ∧ (succG p q s c).1 ≤ F))
      || decide (phi (succG p q s c).1 (succG p q s c).2 =
          addPoint (phi s.1 s.2) (u33 (turn c s.2)))))

/-- A successful `closedCheck` gives closure. -/
theorem closed_of_check {p q F : Int} {S : List (Int × Direction)}
    (hcheck : closedCheck p q F S = true) {s : Int × Direction} {c : Bool}
    (hs : s ∈ S) (hleg : 0 ≤ (succG p q s c).1 ∧ (succG p q s c).1 ≤ F) :
    succG p q s c ∈ S := by
  have hc : c ∈ [false, true] := by cases c <;> decide
  have hall := (List.all_eq_true.mp hcheck) c hc
  have hall' := (List.all_eq_true.mp hall) s hs
  simp only [Bool.or_eq_true] at hall'
  rcases hall' with hneg | hmem
  · exact False.elim (of_decide_eq_true hneg hleg)
  · exact of_decide_eq_true hmem

/-- A successful `potCheck` gives the potential recurrence. -/
theorem pot_of_check {p q F : Int} {S : List (Int × Direction)}
    {phi : Int → Direction → Point}
    (hcheck : potCheck p q F S phi = true) {s : Int × Direction} {c : Bool}
    (hs : s ∈ S) (hleg : 0 ≤ (succG p q s c).1 ∧ (succG p q s c).1 ≤ F) :
    phi (succG p q s c).1 (succG p q s c).2 =
      addPoint (phi s.1 s.2) (u33 (turn c s.2)) := by
  have hc : c ∈ [false, true] := by cases c <;> decide
  have hall := (List.all_eq_true.mp hcheck) c hc
  have hall' := (List.all_eq_true.mp hall) s hs
  simp only [Bool.or_eq_true] at hall'
  rcases hall' with hneg | hmem
  · exact False.elim (of_decide_eq_true hneg hleg)
  · exact of_decide_eq_true hmem


/-! ## 1. Instance `(1, -5)` (`p = 5`, `q = 1`): depth `9` -/

/-- Reachable states of the level walk at the boundary depth `F = 8`
(`r34_tables_probe.py`). -/
def S51 : List (Int × Direction) :=
  [(0, .west), (1, .north), (1, .south), (2, .west), (3, .north), (5, .south), (6, .east), (7, .north), (7, .south), (8, .east)]

/-- The boundary potential `phi : Int -> Direction -> Point` at depth `F = 8`.
Entries not listed at a given heading are `(0, 0)`. -/
def phi51 (L : Int) (d : Direction) : Point :=
  match d with
  | .east => if L = 6 then (0, -2) else (0, 0)
  | .north => if L = 1 then (-1, -2) else if L = 3 then (-1, 0) else if L = 7 then (0, -1) else (0, 0)
  | .west => if L = 0 then (-1, -3) else if L = 2 then (-1, -1) else (0, 0)
  | .south => if L = 1 then (-1, -2) else if L = 5 then (0, -3) else if L = 7 then (0, -1) else (0, 0)

theorem closedCheck51 : closedCheck 5 1 8 S51 = true := by decide

theorem potCheck51 : potCheck 5 1 8 S51 phi51 = true := by decide

/-- The top-east phase `(8, .east)` is in `S51`. -/
theorem start51 : (8, .east) ∈ S51 := by decide

/-- Closure of `S51` under legal successors. -/
theorem closed51 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S51)
    (hleg : 0 ≤ (succG 5 1 s c).1 ∧ (succG 5 1 s c).1 ≤ 8) :
    succG 5 1 s c ∈ S51 :=
  closed_of_check closedCheck51 hs hleg

/-- The potential recurrence of `phi51` on the edges of `S51`. -/
theorem pot51 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S51)
    (hleg : 0 ≤ (succG 5 1 s c).1 ∧ (succG 5 1 s c).1 ≤ 8) :
    phi51 (succG 5 1 s c).1 (succG 5 1 s c).2 =
      addPoint (phi51 s.1 s.2) (u33 (turn c s.2)) :=
  pot_of_check potCheck51 hs hleg

/-- **Every depth `H <= 8` is impossible for drift `(1, -5)`.**  The
trajectory is measured in the fixed floor `M - 8`: since `H <= 8` its
levels lie in `[8 - H, 8]`, a subset of the graph `S51`, and `phi51`
forces its displacement over one period to vanish. -/
theorem no_drift_51 {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat} {H : Int}
    (hHle : H ≤ 8)
    (hper : wordTrace w (n0 + P) =
        (addPoint (1, -5) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl 5 1 (wordPos w n0) = M)
    (hmax : ∀ m, lvl 5 1 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - H ≤ lvl 5 1 (wordPos w m)) :
    False := by
  have hmem : ∀ n, sigmaG 5 1 8 w M n0 n ∈ S51 := by
    intro n
    induction n with
    | zero =>
        rw [sigmaG_zero (p := 5) (q := 1) (F := 8) hlev0 hdir0]
        exact start51
    | succ n ih =>
        have hσ := sigmaG_succ 5 1 8 w M n0 n
        rw [hσ]
        refine closed51 ih ?_
        rw [← hσ]
        exact rangeG hmax hmin hHle (n0 + (n + 1))
  have hstep : ∀ n, phi51 (sigmaG 5 1 8 w M n0 (n + 1)).1
        (sigmaG 5 1 8 w M n0 (n + 1)).2 =
      addPoint (phi51 (sigmaG 5 1 8 w M n0 n).1
        (sigmaG 5 1 8 w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaG_succ 5 1 8 w M n0 n
    rw [hσ]
    have hleg : 0 ≤ (succG 5 1 (sigmaG 5 1 8 w M n0 n) (w (n0 + n))).1 ∧
        (succG 5 1 (sigmaG 5 1 8 w M n0 n) (w (n0 + n))).1 ≤ 8 := by
      rw [← hσ]
      exact rangeG hmax hmin hHle (n0 + (n + 1))
    have hrec := pot51 (s := sigmaG 5 1 8 w M n0 n) (c := w (n0 + n))
      (hmem n) hleg
    rw [hrec]
    apply congrArg (fun t => addPoint (phi51 (sigmaG 5 1 8 w M n0 n).1
      (sigmaG 5 1 8 w M n0 n).2) t)
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u33 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u33]
    simpa [sigmaG] using hdisp.symm
  have hperσ : sigmaG 5 1 8 w M n0 P = sigmaG 5 1 8 w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (1, -5) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      rw [hper]
    apply Prod.ext
    · have hlvl : lvl 5 1 (addPoint (1, -5) (wordPos w n0)) =
          lvl 5 1 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      dsimp [sigmaG]
      rw [hpos, hlvl]
    · simpa [sigmaG] using hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (1, -5) := by
    have hpos : wordPos w (n0 + P) = addPoint (1, -5) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaG 5 1 8 w M n0 n)
    (Φ := phi51) (P := P) (w := w) (v := (1, -5))
    hperσ hdrift (by decide) hstep

/-- **Tight bound for `(1, -5)` (Table 32.5): `9 ≤ H`.** -/
theorem one_five_depth_nine {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (1, -5))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 5 1 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 5 1 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 5 1 (wordPos (repeatWord P w) m)) :
    9 ≤ H := by
  by_cases hHge : 9 ≤ H
  · exact hHge
  · exfalso
    have hHle : H ≤ 8 := by omega
    obtain ⟨n0, _hn0pos, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := 5) (b := 1) (P := P) (w := w) (M := M)
        (by decide) (by decide) h hdrift hMex hmaxP
    have hper : wordTrace (repeatWord P w) (n0 + P) =
        (addPoint (1, -5) (wordPos (repeatWord P w) n0),
          (wordTrace (repeatWord P w) n0).2) := by
      have hh := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at hh
      exact hh
    exact no_drift_51 (P := P) (w := repeatWord P w) (M := M) (n0 := n0) (H := H)
      hHle hper hdir0 hlev0 hmax hH


/-! ## 2. Instance `(2, -5)` (`p = 5`, `q = 2`): depth `10` -/

/-- Reachable states of the level walk at the boundary depth `F = 9`
(`r34_tables_probe.py`). -/
def S52 : List (Int × Direction) :=
  [(0, .south), (1, .west), (2, .west), (3, .north), (3, .south), (4, .north), (5, .east), (6, .south), (7, .north), (7, .south), (8, .east), (9, .east)]

/-- The boundary potential `phi : Int -> Direction -> Point` at depth `F = 9`.
Entries not listed at a given heading are `(0, 0)`. -/
def phi52 (L : Int) (d : Direction) : Point :=
  match d with
  | .east => if L = 5 then (0, -2) else if L = 8 then (1, -3) else (0, 0)
  | .north => if L = 3 then (0, -3) else if L = 4 then (-1, 0) else if L = 7 then (0, -1) else (0, 0)
  | .west => if L = 1 then (0, -4) else if L = 2 then (-1, -1) else (0, 0)
  | .south => if L = 0 then (-1, -2) else if L = 3 then (0, -3) else if L = 6 then (1, -4) else if L = 7 then (0, -1) else (0, 0)

theorem closedCheck52 : closedCheck 5 2 9 S52 = true := by decide

theorem potCheck52 : potCheck 5 2 9 S52 phi52 = true := by decide

/-- The top-east phase `(9, .east)` is in `S52`. -/
theorem start52 : (9, .east) ∈ S52 := by decide

/-- Closure of `S52` under legal successors. -/
theorem closed52 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S52)
    (hleg : 0 ≤ (succG 5 2 s c).1 ∧ (succG 5 2 s c).1 ≤ 9) :
    succG 5 2 s c ∈ S52 :=
  closed_of_check closedCheck52 hs hleg

/-- The potential recurrence of `phi52` on the edges of `S52`. -/
theorem pot52 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S52)
    (hleg : 0 ≤ (succG 5 2 s c).1 ∧ (succG 5 2 s c).1 ≤ 9) :
    phi52 (succG 5 2 s c).1 (succG 5 2 s c).2 =
      addPoint (phi52 s.1 s.2) (u33 (turn c s.2)) :=
  pot_of_check potCheck52 hs hleg

/-- **Every depth `H <= 9` is impossible for drift `(2, -5)`.**  The
trajectory is measured in the fixed floor `M - 9`: since `H <= 9` its
levels lie in `[9 - H, 9]`, a subset of the graph `S52`, and `phi52`
forces its displacement over one period to vanish. -/
theorem no_drift_52 {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat} {H : Int}
    (hHle : H ≤ 9)
    (hper : wordTrace w (n0 + P) =
        (addPoint (2, -5) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl 5 2 (wordPos w n0) = M)
    (hmax : ∀ m, lvl 5 2 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - H ≤ lvl 5 2 (wordPos w m)) :
    False := by
  have hmem : ∀ n, sigmaG 5 2 9 w M n0 n ∈ S52 := by
    intro n
    induction n with
    | zero =>
        rw [sigmaG_zero (p := 5) (q := 2) (F := 9) hlev0 hdir0]
        exact start52
    | succ n ih =>
        have hσ := sigmaG_succ 5 2 9 w M n0 n
        rw [hσ]
        refine closed52 ih ?_
        rw [← hσ]
        exact rangeG hmax hmin hHle (n0 + (n + 1))
  have hstep : ∀ n, phi52 (sigmaG 5 2 9 w M n0 (n + 1)).1
        (sigmaG 5 2 9 w M n0 (n + 1)).2 =
      addPoint (phi52 (sigmaG 5 2 9 w M n0 n).1
        (sigmaG 5 2 9 w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaG_succ 5 2 9 w M n0 n
    rw [hσ]
    have hleg : 0 ≤ (succG 5 2 (sigmaG 5 2 9 w M n0 n) (w (n0 + n))).1 ∧
        (succG 5 2 (sigmaG 5 2 9 w M n0 n) (w (n0 + n))).1 ≤ 9 := by
      rw [← hσ]
      exact rangeG hmax hmin hHle (n0 + (n + 1))
    have hrec := pot52 (s := sigmaG 5 2 9 w M n0 n) (c := w (n0 + n))
      (hmem n) hleg
    rw [hrec]
    apply congrArg (fun t => addPoint (phi52 (sigmaG 5 2 9 w M n0 n).1
      (sigmaG 5 2 9 w M n0 n).2) t)
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u33 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u33]
    simpa [sigmaG] using hdisp.symm
  have hperσ : sigmaG 5 2 9 w M n0 P = sigmaG 5 2 9 w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (2, -5) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      rw [hper]
    apply Prod.ext
    · have hlvl : lvl 5 2 (addPoint (2, -5) (wordPos w n0)) =
          lvl 5 2 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      dsimp [sigmaG]
      rw [hpos, hlvl]
    · simpa [sigmaG] using hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (2, -5) := by
    have hpos : wordPos w (n0 + P) = addPoint (2, -5) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaG 5 2 9 w M n0 n)
    (Φ := phi52) (P := P) (w := w) (v := (2, -5))
    hperσ hdrift (by decide) hstep

/-- **Tight bound for `(2, -5)` (Table 32.5): `10 ≤ H`.** -/
theorem two_five_depth_ten {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (2, -5))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 5 2 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 5 2 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 5 2 (wordPos (repeatWord P w) m)) :
    10 ≤ H := by
  by_cases hHge : 10 ≤ H
  · exact hHge
  · exfalso
    have hHle : H ≤ 9 := by omega
    obtain ⟨n0, _hn0pos, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := 5) (b := 2) (P := P) (w := w) (M := M)
        (by decide) (by decide) h hdrift hMex hmaxP
    have hper : wordTrace (repeatWord P w) (n0 + P) =
        (addPoint (2, -5) (wordPos (repeatWord P w) n0),
          (wordTrace (repeatWord P w) n0).2) := by
      have hh := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at hh
      exact hh
    exact no_drift_52 (P := P) (w := repeatWord P w) (M := M) (n0 := n0) (H := H)
      hHle hper hdir0 hlev0 hmax hH


/-! ## 3. Instance `(2, -7)` (`p = 7`, `q = 2`): depth `15` -/

/-- Reachable states of the level walk at the boundary depth `F = 14`
(`r34_tables_probe.py`). -/
def S72 : List (Int × Direction) :=
  [(0, .west), (1, .west), (2, .north), (2, .south), (3, .north), (3, .south), (4, .west), (5, .west), (6, .north), (7, .north), (7, .south), (8, .south), (9, .east), (10, .east), (11, .north), (11, .south), (12, .north), (12, .south), (13, .east), (14, .east)]

/-- The boundary potential `phi : Int -> Direction -> Point` at depth `F = 14`.
Entries not listed at a given heading are `(0, 0)`. -/
def phi72 (L : Int) (d : Direction) : Point :=
  match d with
  | .east => if L = 9 then (-1, 1) else if L = 10 then (0, -2) else if L = 13 then (-1, 3) else (0, 0)
  | .north => if L = 2 then (-2, 1) else if L = 3 then (-1, -2) else if L = 6 then (-2, 3) else if L = 7 then (-1, 0) else if L = 11 then (-1, 2) else if L = 12 then (0, -1) else (0, 0)
  | .west => if L = 0 then (-2, 0) else if L = 1 then (-1, -3) else if L = 4 then (-2, 2) else if L = 5 then (-1, -1) else (0, 0)
  | .south => if L = 2 then (-2, 1) else if L = 3 then (-1, -2) else if L = 7 then (-1, 0) else if L = 8 then (0, -3) else if L = 11 then (-1, 2) else if L = 12 then (0, -1) else (0, 0)

theorem closedCheck72 : closedCheck 7 2 14 S72 = true := by decide

theorem potCheck72 : potCheck 7 2 14 S72 phi72 = true := by decide

/-- The top-east phase `(14, .east)` is in `S72`. -/
theorem start72 : (14, .east) ∈ S72 := by decide

/-- Closure of `S72` under legal successors. -/
theorem closed72 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S72)
    (hleg : 0 ≤ (succG 7 2 s c).1 ∧ (succG 7 2 s c).1 ≤ 14) :
    succG 7 2 s c ∈ S72 :=
  closed_of_check closedCheck72 hs hleg

/-- The potential recurrence of `phi72` on the edges of `S72`. -/
theorem pot72 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S72)
    (hleg : 0 ≤ (succG 7 2 s c).1 ∧ (succG 7 2 s c).1 ≤ 14) :
    phi72 (succG 7 2 s c).1 (succG 7 2 s c).2 =
      addPoint (phi72 s.1 s.2) (u33 (turn c s.2)) :=
  pot_of_check potCheck72 hs hleg

/-- **Every depth `H <= 14` is impossible for drift `(2, -7)`.**  The
trajectory is measured in the fixed floor `M - 14`: since `H <= 14` its
levels lie in `[14 - H, 14]`, a subset of the graph `S72`, and `phi72`
forces its displacement over one period to vanish. -/
theorem no_drift_72 {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat} {H : Int}
    (hHle : H ≤ 14)
    (hper : wordTrace w (n0 + P) =
        (addPoint (2, -7) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl 7 2 (wordPos w n0) = M)
    (hmax : ∀ m, lvl 7 2 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - H ≤ lvl 7 2 (wordPos w m)) :
    False := by
  have hmem : ∀ n, sigmaG 7 2 14 w M n0 n ∈ S72 := by
    intro n
    induction n with
    | zero =>
        rw [sigmaG_zero (p := 7) (q := 2) (F := 14) hlev0 hdir0]
        exact start72
    | succ n ih =>
        have hσ := sigmaG_succ 7 2 14 w M n0 n
        rw [hσ]
        refine closed72 ih ?_
        rw [← hσ]
        exact rangeG hmax hmin hHle (n0 + (n + 1))
  have hstep : ∀ n, phi72 (sigmaG 7 2 14 w M n0 (n + 1)).1
        (sigmaG 7 2 14 w M n0 (n + 1)).2 =
      addPoint (phi72 (sigmaG 7 2 14 w M n0 n).1
        (sigmaG 7 2 14 w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaG_succ 7 2 14 w M n0 n
    rw [hσ]
    have hleg : 0 ≤ (succG 7 2 (sigmaG 7 2 14 w M n0 n) (w (n0 + n))).1 ∧
        (succG 7 2 (sigmaG 7 2 14 w M n0 n) (w (n0 + n))).1 ≤ 14 := by
      rw [← hσ]
      exact rangeG hmax hmin hHle (n0 + (n + 1))
    have hrec := pot72 (s := sigmaG 7 2 14 w M n0 n) (c := w (n0 + n))
      (hmem n) hleg
    rw [hrec]
    apply congrArg (fun t => addPoint (phi72 (sigmaG 7 2 14 w M n0 n).1
      (sigmaG 7 2 14 w M n0 n).2) t)
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u33 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u33]
    simpa [sigmaG] using hdisp.symm
  have hperσ : sigmaG 7 2 14 w M n0 P = sigmaG 7 2 14 w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (2, -7) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      rw [hper]
    apply Prod.ext
    · have hlvl : lvl 7 2 (addPoint (2, -7) (wordPos w n0)) =
          lvl 7 2 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      dsimp [sigmaG]
      rw [hpos, hlvl]
    · simpa [sigmaG] using hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (2, -7) := by
    have hpos : wordPos w (n0 + P) = addPoint (2, -7) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaG 7 2 14 w M n0 n)
    (Φ := phi72) (P := P) (w := w) (v := (2, -7))
    hperσ hdrift (by decide) hstep

/-- **Tight bound for `(2, -7)` (Table 32.5): `15 ≤ H`.** -/
theorem two_seven_depth_fifteen {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (2, -7))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 7 2 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 7 2 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 7 2 (wordPos (repeatWord P w) m)) :
    15 ≤ H := by
  by_cases hHge : 15 ≤ H
  · exact hHge
  · exfalso
    have hHle : H ≤ 14 := by omega
    obtain ⟨n0, _hn0pos, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := 7) (b := 2) (P := P) (w := w) (M := M)
        (by decide) (by decide) h hdrift hMex hmaxP
    have hper : wordTrace (repeatWord P w) (n0 + P) =
        (addPoint (2, -7) (wordPos (repeatWord P w) n0),
          (wordTrace (repeatWord P w) n0).2) := by
      have hh := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at hh
      exact hh
    exact no_drift_72 (P := P) (w := repeatWord P w) (M := M) (n0 := n0) (H := H)
      hHle hper hdir0 hlev0 hmax hH


/-! ## 4. Instance `(3, -8)` (`p = 8`, `q = 3`): depth `16` -/

/-- Reachable states of the level walk at the boundary depth `F = 15`
(`r34_tables_probe.py`). -/
def S83 : List (Int × Direction) :=
  [(0, .south), (1, .south), (2, .west), (3, .west), (4, .west), (5, .north), (5, .south), (6, .north), (6, .south), (7, .north), (8, .east), (9, .east), (10, .south), (11, .north), (11, .south), (12, .north), (12, .south), (13, .east), (14, .east), (15, .east)]

/-- The boundary potential `phi : Int -> Direction -> Point` at depth `F = 15`.
Entries not listed at a given heading are `(0, 0)`. -/
def phi83 (L : Int) (d : Direction) : Point :=
  match d with
  | .east => if L = 8 then (1, -5) else if L = 9 then (0, -2) else if L = 13 then (2, -6) else if L = 14 then (1, -3) else (0, 0)
  | .north => if L = 5 then (1, -6) else if L = 6 then (0, -3) else if L = 7 then (-1, 0) else if L = 11 then (1, -4) else if L = 12 then (0, -1) else (0, 0)
  | .west => if L = 2 then (1, -7) else if L = 3 then (0, -4) else if L = 4 then (-1, -1) else (0, 0)
  | .south => if L = 0 then (0, -5) else if L = 1 then (-1, -2) else if L = 5 then (1, -6) else if L = 6 then (0, -3) else if L = 10 then (2, -7) else if L = 11 then (1, -4) else if L = 12 then (0, -1) else (0, 0)

theorem closedCheck83 : closedCheck 8 3 15 S83 = true := by decide

theorem potCheck83 : potCheck 8 3 15 S83 phi83 = true := by decide

/-- The top-east phase `(15, .east)` is in `S83`. -/
theorem start83 : (15, .east) ∈ S83 := by decide

/-- Closure of `S83` under legal successors. -/
theorem closed83 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S83)
    (hleg : 0 ≤ (succG 8 3 s c).1 ∧ (succG 8 3 s c).1 ≤ 15) :
    succG 8 3 s c ∈ S83 :=
  closed_of_check closedCheck83 hs hleg

/-- The potential recurrence of `phi83` on the edges of `S83`. -/
theorem pot83 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S83)
    (hleg : 0 ≤ (succG 8 3 s c).1 ∧ (succG 8 3 s c).1 ≤ 15) :
    phi83 (succG 8 3 s c).1 (succG 8 3 s c).2 =
      addPoint (phi83 s.1 s.2) (u33 (turn c s.2)) :=
  pot_of_check potCheck83 hs hleg

/-- **Every depth `H <= 15` is impossible for drift `(3, -8)`.**  The
trajectory is measured in the fixed floor `M - 15`: since `H <= 15` its
levels lie in `[15 - H, 15]`, a subset of the graph `S83`, and `phi83`
forces its displacement over one period to vanish. -/
theorem no_drift_83 {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat} {H : Int}
    (hHle : H ≤ 15)
    (hper : wordTrace w (n0 + P) =
        (addPoint (3, -8) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl 8 3 (wordPos w n0) = M)
    (hmax : ∀ m, lvl 8 3 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - H ≤ lvl 8 3 (wordPos w m)) :
    False := by
  have hmem : ∀ n, sigmaG 8 3 15 w M n0 n ∈ S83 := by
    intro n
    induction n with
    | zero =>
        rw [sigmaG_zero (p := 8) (q := 3) (F := 15) hlev0 hdir0]
        exact start83
    | succ n ih =>
        have hσ := sigmaG_succ 8 3 15 w M n0 n
        rw [hσ]
        refine closed83 ih ?_
        rw [← hσ]
        exact rangeG hmax hmin hHle (n0 + (n + 1))
  have hstep : ∀ n, phi83 (sigmaG 8 3 15 w M n0 (n + 1)).1
        (sigmaG 8 3 15 w M n0 (n + 1)).2 =
      addPoint (phi83 (sigmaG 8 3 15 w M n0 n).1
        (sigmaG 8 3 15 w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaG_succ 8 3 15 w M n0 n
    rw [hσ]
    have hleg : 0 ≤ (succG 8 3 (sigmaG 8 3 15 w M n0 n) (w (n0 + n))).1 ∧
        (succG 8 3 (sigmaG 8 3 15 w M n0 n) (w (n0 + n))).1 ≤ 15 := by
      rw [← hσ]
      exact rangeG hmax hmin hHle (n0 + (n + 1))
    have hrec := pot83 (s := sigmaG 8 3 15 w M n0 n) (c := w (n0 + n))
      (hmem n) hleg
    rw [hrec]
    apply congrArg (fun t => addPoint (phi83 (sigmaG 8 3 15 w M n0 n).1
      (sigmaG 8 3 15 w M n0 n).2) t)
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u33 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u33]
    simpa [sigmaG] using hdisp.symm
  have hperσ : sigmaG 8 3 15 w M n0 P = sigmaG 8 3 15 w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -8) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      rw [hper]
    apply Prod.ext
    · have hlvl : lvl 8 3 (addPoint (3, -8) (wordPos w n0)) =
          lvl 8 3 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      dsimp [sigmaG]
      rw [hpos, hlvl]
    · simpa [sigmaG] using hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (3, -8) := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -8) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaG 8 3 15 w M n0 n)
    (Φ := phi83) (P := P) (w := w) (v := (3, -8))
    hperσ hdrift (by decide) hstep

/-- **Tight bound for `(3, -8)` (Table 32.5): `16 ≤ H`.** -/
theorem three_eight_depth_sixteen {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -8))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 8 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 8 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 8 3 (wordPos (repeatWord P w) m)) :
    16 ≤ H := by
  by_cases hHge : 16 ≤ H
  · exact hHge
  · exfalso
    have hHle : H ≤ 15 := by omega
    obtain ⟨n0, _hn0pos, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := 8) (b := 3) (P := P) (w := w) (M := M)
        (by decide) (by decide) h hdrift hMex hmaxP
    have hper : wordTrace (repeatWord P w) (n0 + P) =
        (addPoint (3, -8) (wordPos (repeatWord P w) n0),
          (wordTrace (repeatWord P w) n0).2) := by
      have hh := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at hh
      exact hh
    exact no_drift_83 (P := P) (w := repeatWord P w) (M := M) (n0 := n0) (H := H)
      hHle hper hdir0 hlev0 hmax hH


/-! ## 5. Instance `(3, -10)` (`p = 10`, `q = 3`): depth `22` -/

/-- Reachable states of the level walk at the boundary depth `F = 21`
(`r34_tables_probe.py`). -/
def S103 : List (Int × Direction) :=
  [(0, .west), (1, .west), (2, .west), (3, .north), (3, .south), (4, .north), (4, .south), (5, .north), (5, .south), (6, .west), (7, .west), (8, .west), (9, .north), (10, .north), (10, .south), (11, .north), (11, .south), (12, .south), (13, .east), (14, .east), (15, .east), (16, .north), (16, .south), (17, .north), (17, .south), (18, .north), (18, .south), (19, .east), (20, .east), (21, .east)]

/-- The boundary potential `phi : Int -> Direction -> Point` at depth `F = 21`.
Entries not listed at a given heading are `(0, 0)`. -/
def phi103 (L : Int) (d : Direction) : Point :=
  match d with
  | .east => if L = 13 then (-2, 4) else if L = 14 then (-1, 1) else if L = 15 then (0, -2) else if L = 19 then (-2, 6) else if L = 20 then (-1, 3) else (0, 0)
  | .north => if L = 3 then (-3, 4) else if L = 4 then (-2, 1) else if L = 5 then (-1, -2) else if L = 9 then (-3, 6) else if L = 10 then (-2, 3) else if L = 11 then (-1, 0) else if L = 16 then (-2, 5) else if L = 17 then (-1, 2) else if L = 18 then (0, -1) else (0, 0)
  | .west => if L = 0 then (-3, 3) else if L = 1 then (-2, 0) else if L = 2 then (-1, -3) else if L = 6 then (-3, 5) else if L = 7 then (-2, 2) else if L = 8 then (-1, -1) else (0, 0)
  | .south => if L = 3 then (-3, 4) else if L = 4 then (-2, 1) else if L = 5 then (-1, -2) else if L = 10 then (-2, 3) else if L = 11 then (-1, 0) else if L = 12 then (0, -3) else if L = 16 then (-2, 5) else if L = 17 then (-1, 2) else if L = 18 then (0, -1) else (0, 0)

theorem closedCheck103 : closedCheck 10 3 21 S103 = true := by decide

theorem potCheck103 : potCheck 10 3 21 S103 phi103 = true := by decide

/-- The top-east phase `(21, .east)` is in `S103`. -/
theorem start103 : (21, .east) ∈ S103 := by decide

/-- Closure of `S103` under legal successors. -/
theorem closed103 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S103)
    (hleg : 0 ≤ (succG 10 3 s c).1 ∧ (succG 10 3 s c).1 ≤ 21) :
    succG 10 3 s c ∈ S103 :=
  closed_of_check closedCheck103 hs hleg

/-- The potential recurrence of `phi103` on the edges of `S103`. -/
theorem pot103 {s : Int × Direction} {c : Bool}
    (hs : s ∈ S103)
    (hleg : 0 ≤ (succG 10 3 s c).1 ∧ (succG 10 3 s c).1 ≤ 21) :
    phi103 (succG 10 3 s c).1 (succG 10 3 s c).2 =
      addPoint (phi103 s.1 s.2) (u33 (turn c s.2)) :=
  pot_of_check potCheck103 hs hleg

/-- **Every depth `H <= 21` is impossible for drift `(3, -10)`.**  The
trajectory is measured in the fixed floor `M - 21`: since `H <= 21` its
levels lie in `[21 - H, 21]`, a subset of the graph `S103`, and `phi103`
forces its displacement over one period to vanish. -/
theorem no_drift_103 {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat} {H : Int}
    (hHle : H ≤ 21)
    (hper : wordTrace w (n0 + P) =
        (addPoint (3, -10) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl 10 3 (wordPos w n0) = M)
    (hmax : ∀ m, lvl 10 3 (wordPos w m) ≤ M)
    (hmin : ∀ m, M - H ≤ lvl 10 3 (wordPos w m)) :
    False := by
  have hmem : ∀ n, sigmaG 10 3 21 w M n0 n ∈ S103 := by
    intro n
    induction n with
    | zero =>
        rw [sigmaG_zero (p := 10) (q := 3) (F := 21) hlev0 hdir0]
        exact start103
    | succ n ih =>
        have hσ := sigmaG_succ 10 3 21 w M n0 n
        rw [hσ]
        refine closed103 ih ?_
        rw [← hσ]
        exact rangeG hmax hmin hHle (n0 + (n + 1))
  have hstep : ∀ n, phi103 (sigmaG 10 3 21 w M n0 (n + 1)).1
        (sigmaG 10 3 21 w M n0 (n + 1)).2 =
      addPoint (phi103 (sigmaG 10 3 21 w M n0 n).1
        (sigmaG 10 3 21 w M n0 n).2)
        (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hσ := sigmaG_succ 10 3 21 w M n0 n
    rw [hσ]
    have hleg : 0 ≤ (succG 10 3 (sigmaG 10 3 21 w M n0 n) (w (n0 + n))).1 ∧
        (succG 10 3 (sigmaG 10 3 21 w M n0 n) (w (n0 + n))).1 ≤ 21 := by
      rw [← hσ]
      exact rangeG hmax hmin hHle (n0 + (n + 1))
    have hrec := pot103 (s := sigmaG 10 3 21 w M n0 n) (c := w (n0 + n))
      (hmem n) hleg
    rw [hrec]
    apply congrArg (fun t => addPoint (phi103 (sigmaG 10 3 21 w M n0 n).1
      (sigmaG 10 3 21 w M n0 n).2) t)
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n)) (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    have hdisp : subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n)) =
        u33 (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := by
      rw [hpos, subPoint_move_u33]
    simpa [sigmaG] using hdisp.symm
  have hperσ : sigmaG 10 3 21 w M n0 P = sigmaG 10 3 21 w M n0 0 := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -10) (wordPos w n0) :=
      congrArg Prod.fst hper
    have hdir : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
      rw [hper]
    apply Prod.ext
    · have hlvl : lvl 10 3 (addPoint (3, -10) (wordPos w n0)) =
          lvl 10 3 (wordPos w n0) := by
        rw [lvl_addPoint]
        simp only [lvl]
        omega
      dsimp [sigmaG]
      rw [hpos, hlvl]
    · simpa [sigmaG] using hdir
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (3, -10) := by
    have hpos : wordPos w (n0 + P) = addPoint (3, -10) (wordPos w n0) :=
      congrArg Prod.fst hper
    rw [hpos]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0) (σ := fun n => sigmaG 10 3 21 w M n0 n)
    (Φ := phi103) (P := P) (w := w) (v := (3, -10))
    hperσ hdrift (by decide) hstep

/-- **Tight bound for `(3, -10)` (Table 32.5): `22 ≤ H`.** -/
theorem three_ten_depth_twentytwo {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (3, -10))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl 10 3 (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl 10 3 (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl 10 3 (wordPos (repeatWord P w) m)) :
    22 ≤ H := by
  by_cases hHge : 22 ≤ H
  · exact hHge
  · exfalso
    have hHle : H ≤ 21 := by omega
    obtain ⟨n0, _hn0pos, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := 10) (b := 3) (P := P) (w := w) (M := M)
        (by decide) (by decide) h hdrift hMex hmaxP
    have hper : wordTrace (repeatWord P w) (n0 + P) =
        (addPoint (3, -10) (wordPos (repeatWord P w) n0),
          (wordTrace (repeatWord P w) n0).2) := by
      have hh := repeatWord_trace_period (P := P) (w := w) h.1 n0
      rw [hdrift] at hh
      exact hh
    exact no_drift_103 (P := P) (w := repeatWord P w) (M := M) (n0 := n0) (H := H)
      hHle hper hdir0 hlev0 hmax hH


end Structural34Tables
end LangtonsAnt
