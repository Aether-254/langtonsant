/-
CaseI100Family20Prefix.lean -- PREFIX module for the TWENTIETH Case I family
(q = 10), research track D.

    *** FAMILY IDENTIFICATION (verified against FamilyLadderRegistry) ***
    Ladder rule (FamilyLadderRegistry, c = n - 8): the n-th family is
    (a, b) = (c*t - 1, (c-1)*t - 1),  q = c - 2.
    Fam18 (c = 10) = (10t-1, 9t-1); Fam19 (c = 11) = (11t-1, 10t-1).
    Hence this file's object is

        TWENTIETH family,  q = 10 :  (a, b) = (12 * t - 1, 11 * t - 1),  t >= 4,
        r = b - q*t = t - 1.

    NOTE ON THE BRIEF'S NUMERALS.  The lane brief wrote "family 20 :
    c = 11, (11t-1, 10t-1), coefficient ratio 10/11".  Those are the
    FAMILY 19 values (c = 11 gives q = c - 2 = 9, not 10), already delivered
    by CaseI96Family18Assembly.lean.  By the canonical registry the TWENTIETH
    family is c = 12 (q = 10), so this module uses
        a100 = 12t - 1,  b100 = 11t - 1,  X coefficient 11,  c coefficient 12,
        cap100 = 34t - 3 + m.
    This is the only choice consistent with BOTH "family 20" and "q = 10"
    (the brief's "c = 11" and "10/11" contradict "q = 10" under q = c - 2).

    WHAT IS LEFT OPEN
    -----------------
    This is a PREFIX module, not a closure.  It provides:
      (a) the family parameters, cap, and the staircase potential `phi100`;
      (b) 12 independent single-step "run reduction" lemmas `case100_*` (each
          proves `phi100` advances by the unit displacement of the successor
          heading, by `omega` only, one offset class at a time);
      (c) the reachable-state predicate `pred100` over a documented PREFIX table
          of clause lists, plus a clause-count theorem proved by `decide`
          (this is COUNTING, NOT completeness);
      (d) the explicitly declared, NOT-proved universal step lemma
          `caseI100_step_open : Prop`, together with the OPEN
          `caseI100_no_drift_open` and `caseI100_q10_full_linear_excess_open`.

    族 20 未证明，禁止计入族账。  The full BFS-verified successor table
    (for q = 10), the exhaustive cover lemma, `no_drift_of_depth_cap100`, and the
    sharp linear-excess bound are all still OPEN.  This module only closes the
    12 classes listed below.

    Potential (Round-78 staircase with q = 10, eleven offset runs j = 0..10):

        phi100(L) = (X(k,o), k + c(k,o)),
        X = 11o - 11m - 1 - b*j,   c = -12o + 12m - 2 + a*j.

    Everything below is pure kernel: no `sorry`, no `axiom`, no `native_decide`,
    no `Lean.ofReduceBool`, no `opaque`, no `unsafe`, no `implemented_by`.
    `decide` is used only on the closed clause-count and witness numerals.

    What this does NOT license
    --------------------------
    - Family 20 (q = 10, (12 * t - 1, 11 * t - 1)) is NOT proved.  族 20 未证明，
      禁止计入族账。
    - `pred100_clause_count` counts the 12 band-1 prefix clauses; it is
      COUNTING, NOT COMPLETENESS.  The full multi-band q = 10 successor table
      remains OPEN.
    - This is a PREFIX delivery, not a family closure; it does NOT license the
      family ledger, the exhaustive cover, no-drift, or the sharp excess bound.

Gate:

  cd /root/langtonsant/scratch-codex/persist-d
  export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
  /usr/local/bin/lean -M1536 -DwarningAsError=true CaseI100Family20Prefix.lean
-/

import Structural34Q1

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace CaseI100

open Structural29 Structural30 Structural31 Structural32 Structural33Pot Structural34Q1

/-! ## 1. Parameters, potential and helpers -/

def a100 (t : Int) : Int := 12 * t - 1
def b100 (t : Int) : Int := 11 * t - 1

/-- The ladder constant `c = 12` for family 20 (documentation; `a100`, `b100`
are exactly `c100_params * t - 1` and `(c100_params - 1) * t - 1`). -/
def c100_params : Int := 12

def m100 (t : Int) : Int := 2 * ((t - 1) / 2) - 2
def cap100 (t : Int) : Int := 34 * t - 3 + m100 t

/-- The band `k = L / b` (`b = 11 * t - 1`), a step function with linear cuts. -/
def k100 (t L : Int) : Int :=
  if L <= 11 * t - 2 then 0
  else if L <= 22 * t - 3 then 1
  else if L <= 33 * t - 4 then 2
  else 3

/-- The offset `o = L - k*b`. -/
def o100 (t L : Int) : Int := L - k100 t L * b100 t

/-- Piecewise-linear potential `phi = (X(k,o), k + c(k,o))`, the Round-78
staircase with `q = 10` (eleven offset runs; the `j` index enters via the step). -/
def X100 (t k o : Int) : Int :=
  if o <= m100 t + 1 then 11 * o - 11 * m100 t - 1
  else if o <= t - 1 then (if k <= 1 then 11 * o - 11 * m100 t - 1 - b100 t else 11 * o - 11 * m100 t - 1)
  else if o <= m100 t + 1 + t then 11 * o - 11 * m100 t - 1 - b100 t
  else if o <= m100 t + 1 + 2 * t then 11 * o - 11 * m100 t - 1 - 2 * b100 t
  else if o <= m100 t + 1 + 3 * t then 11 * o - 11 * m100 t - 1 - 3 * b100 t
  else if o <= m100 t + 1 + 4 * t then 11 * o - 11 * m100 t - 1 - 4 * b100 t
  else if o <= m100 t + 1 + 5 * t then 11 * o - 11 * m100 t - 1 - 5 * b100 t
  else if o <= m100 t + 1 + 6 * t then 11 * o - 11 * m100 t - 1 - 6 * b100 t
  else if o <= m100 t + 1 + 7 * t then 11 * o - 11 * m100 t - 1 - 7 * b100 t
  else if o <= m100 t + 1 + 8 * t then 11 * o - 11 * m100 t - 1 - 8 * b100 t
  else if o <= m100 t + 1 + 9 * t then 11 * o - 11 * m100 t - 1 - 9 * b100 t
  else 11 * o - 11 * m100 t - 1 - 10 * b100 t

def c100 (t k o : Int) : Int :=
  if o <= m100 t + 1 then -(12) * o + 12 * m100 t - 2
  else if o <= t - 1 then (if k <= 1 then -(12) * o + 12 * m100 t - 2 + a100 t else -(12) * o + 12 * m100 t - 2)
  else if o <= m100 t + 1 + t then -(12) * o + 12 * m100 t - 2 + a100 t
  else if o <= m100 t + 1 + 2 * t then -(12) * o + 12 * m100 t - 2 + 2 * a100 t
  else if o <= m100 t + 1 + 3 * t then -(12) * o + 12 * m100 t - 2 + 3 * a100 t
  else if o <= m100 t + 1 + 4 * t then -(12) * o + 12 * m100 t - 2 + 4 * a100 t
  else if o <= m100 t + 1 + 5 * t then -(12) * o + 12 * m100 t - 2 + 5 * a100 t
  else if o <= m100 t + 1 + 6 * t then -(12) * o + 12 * m100 t - 2 + 6 * a100 t
  else if o <= m100 t + 1 + 7 * t then -(12) * o + 12 * m100 t - 2 + 7 * a100 t
  else if o <= m100 t + 1 + 8 * t then -(12) * o + 12 * m100 t - 2 + 8 * a100 t
  else if o <= m100 t + 1 + 9 * t then -(12) * o + 12 * m100 t - 2 + 9 * a100 t
  else -(12) * o + 12 * m100 t - 2 + 10 * a100 t

def phi100 (t L : Int) : Point :=
  (X100 t (k100 t L) (o100 t L), k100 t L + c100 t (k100 t L) (o100 t L))

/-- Unfold `phi100` once: given the band `k` and offset `o`, the potential is
`(X100 t k o, k + c100 t k o)`. -/
theorem phi100_reduce {t L k o : Int} (hk : k100 t L = k) (ho : o100 t L = o) :
    phi100 t L = (X100 t k o, k + c100 t k o) := by
  simp only [phi100, hk, ho]

/-! ## 2. Band, offset and potential reduction lemmas -/

syntax "lac100" : tactic
macro_rules
  | `(tactic| lac100) => `(tactic| first | omega | rfl | (split <;> all_goals lac100))

theorem k100_r0 {t L : Int} (ht : 3 <= t) (h : L <= 11 * t - 2) : k100 t L = 0 := by
  simp only [k100]; lac100

theorem k100_r1 {t L : Int} (ht : 3 <= t) (h1 : 11 * t - 1 <= L) (h2 : L <= 22 * t - 3) : k100 t L = 1 := by
  simp only [k100]; lac100

theorem k100_r2 {t L : Int} (ht : 3 <= t) (h1 : 22 * t - 2 <= L) (h2 : L <= 33 * t - 4) : k100 t L = 2 := by
  simp only [k100]; lac100

theorem k100_r3 {t L : Int} (ht : 3 <= t) (h1 : 33 * t - 3 <= L) : k100 t L = 3 := by
  simp only [k100]; lac100

theorem m100_nonneg {t : Int} (ht : 4 <= t) : 0 <= m100 t := by
  unfold m100
  have h : 1 <= (t - 1) / 2 := (Int.le_ediv_iff_mul_le (by omega : (0:Int) < 2)).2 (by omega)
  omega

theorem m100_le {t : Int} (ht : 4 <= t) : m100 t <= t - 3 := by
  unfold m100
  have h : (t - 1) / 2 * 2 <= t - 1 := Int.ediv_mul_le (t - 1) (by omega : (2:Int) ≠ 0)
  omega

theorem m100_even {t : Int} : ∃ z : Int, m100 t = 2 * z := by
  unfold m100
  refine ⟨(t - 1) / 2 - 1, ?_⟩
  omega

/-- Run 0 (the low lane): `o <= m + 1`. -/
theorem X100_low {t k o : Int} (ht : 4 <= t) (h : o <= m100 t + 1) :
    X100 t k o = 11 * o - 11 * m100 t - 1 := by
  simp [X100, h]

theorem c100_low {t k o : Int} (ht : 4 <= t) (h : o <= m100 t + 1) :
    c100 t k o = -(12) * o + 12 * m100 t - 2 := by
  simp [c100, h]

/-- Run 1: `t <= o <= m + 1 + t`. -/
theorem X100_r1 {t k o : Int} (ht : 4 <= t) (h1 : t <= o) (h2 : o <= m100 t + 1 + t) :
    X100 t k o = 11 * o - 11 * m100 t - 1 - b100 t := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hnegall : ¬ o <= m100 t + 1 ∧ ¬ o <= t - 1 := by omega
  rcases hnegall with ⟨hneg, hneg2⟩
  simp [X100, hneg, hneg2, h2]

theorem c100_r1 {t k o : Int} (ht : 4 <= t) (h1 : t <= o) (h2 : o <= m100 t + 1 + t) :
    c100 t k o = -(12) * o + 12 * m100 t - 2 + a100 t := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hnegall : ¬ o <= m100 t + 1 ∧ ¬ o <= t - 1 := by omega
  rcases hnegall with ⟨hneg, hneg2⟩
  simp [c100, hneg, hneg2, h2]

/-- Run 2: `2 * t <= o <= m + 1 + 2 * t`. -/
theorem X100_r2 {t k o : Int} (ht : 4 <= t) (h1 : 2 * t <= o) (h2 : o <= m100 t + 1 + 2 * t) :
    X100 t k o = 11 * o - 11 * m100 t - 1 - 2 * b100 t := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hnegall : ¬ o <= m100 t + 1 ∧ ¬ o <= t - 1 ∧ ¬ o <= m100 t + 1 + t := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3⟩
  simp [X100, hneg, hneg2, hneg3, h2]

theorem c100_r2 {t k o : Int} (ht : 4 <= t) (h1 : 2 * t <= o) (h2 : o <= m100 t + 1 + 2 * t) :
    c100 t k o = -(12) * o + 12 * m100 t - 2 + 2 * a100 t := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hnegall : ¬ o <= m100 t + 1 ∧ ¬ o <= t - 1 ∧ ¬ o <= m100 t + 1 + t := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3⟩
  simp [c100, hneg, hneg2, hneg3, h2]

/-- Run 3: `3 * t <= o <= m + 1 + 3 * t`. -/
theorem X100_r3 {t k o : Int} (ht : 4 <= t) (h1 : 3 * t <= o) (h2 : o <= m100 t + 1 + 3 * t) :
    X100 t k o = 11 * o - 11 * m100 t - 1 - 3 * b100 t := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hnegall : ¬ o <= m100 t + 1 ∧ ¬ o <= t - 1 ∧ ¬ o <= m100 t + 1 + t ∧ ¬ o <= m100 t + 1 + 2 * t := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4⟩
  simp [X100, hneg, hneg2, hneg3, hneg4, h2]

theorem c100_r3 {t k o : Int} (ht : 4 <= t) (h1 : 3 * t <= o) (h2 : o <= m100 t + 1 + 3 * t) :
    c100 t k o = -(12) * o + 12 * m100 t - 2 + 3 * a100 t := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hnegall : ¬ o <= m100 t + 1 ∧ ¬ o <= t - 1 ∧ ¬ o <= m100 t + 1 + t ∧ ¬ o <= m100 t + 1 + 2 * t := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4⟩
  simp [c100, hneg, hneg2, hneg3, hneg4, h2]

/-- Run 4: `4 * t <= o <= m + 1 + 4 * t`. -/
theorem X100_r4 {t k o : Int} (ht : 4 <= t) (h1 : 4 * t <= o) (h2 : o <= m100 t + 1 + 4 * t) :
    X100 t k o = 11 * o - 11 * m100 t - 1 - 4 * b100 t := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hnegall : ¬ o <= m100 t + 1 ∧ ¬ o <= t - 1 ∧ ¬ o <= m100 t + 1 + t ∧ ¬ o <= m100 t + 1 + 2 * t ∧ ¬ o <= m100 t + 1 + 3 * t := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5⟩
  simp [X100, hneg, hneg2, hneg3, hneg4, hneg5, h2]

theorem c100_r4 {t k o : Int} (ht : 4 <= t) (h1 : 4 * t <= o) (h2 : o <= m100 t + 1 + 4 * t) :
    c100 t k o = -(12) * o + 12 * m100 t - 2 + 4 * a100 t := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hnegall : ¬ o <= m100 t + 1 ∧ ¬ o <= t - 1 ∧ ¬ o <= m100 t + 1 + t ∧ ¬ o <= m100 t + 1 + 2 * t ∧ ¬ o <= m100 t + 1 + 3 * t := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5⟩
  simp [c100, hneg, hneg2, hneg3, hneg4, hneg5, h2]

/-- Run 5: `5 * t <= o <= m + 1 + 5 * t`. -/
theorem X100_r5 {t k o : Int} (ht : 4 <= t) (h1 : 5 * t <= o) (h2 : o <= m100 t + 1 + 5 * t) :
    X100 t k o = 11 * o - 11 * m100 t - 1 - 5 * b100 t := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hnegall : ¬ o <= m100 t + 1 ∧ ¬ o <= t - 1 ∧ ¬ o <= m100 t + 1 + t ∧ ¬ o <= m100 t + 1 + 2 * t ∧ ¬ o <= m100 t + 1 + 3 * t ∧ ¬ o <= m100 t + 1 + 4 * t := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5, hneg6⟩
  simp [X100, hneg, hneg2, hneg3, hneg4, hneg5, hneg6, h2]

theorem c100_r5 {t k o : Int} (ht : 4 <= t) (h1 : 5 * t <= o) (h2 : o <= m100 t + 1 + 5 * t) :
    c100 t k o = -(12) * o + 12 * m100 t - 2 + 5 * a100 t := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hnegall : ¬ o <= m100 t + 1 ∧ ¬ o <= t - 1 ∧ ¬ o <= m100 t + 1 + t ∧ ¬ o <= m100 t + 1 + 2 * t ∧ ¬ o <= m100 t + 1 + 3 * t ∧ ¬ o <= m100 t + 1 + 4 * t := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5, hneg6⟩
  simp [c100, hneg, hneg2, hneg3, hneg4, hneg5, hneg6, h2]


/-! ## 3. Reachable-state predicate `pred100` (PREFIX clause table) -/

/--
The reachable states per heading, as a PREFIX table.  Each heading is a list of
offset classes `(band, run)` written as `k100 t L = k /\ j*t <= o /\ o <= m+1+j*t`
(the parity refinement used in the full CaseI82 table is intentionally omitted;
this module counts clauses, it does not claim closure).  The three runs per
heading are exactly the 12 classes closed by `case100_*` below.  The full
BFS-verified table for q = 10 is TODO.
-/
def clauseE_b1_r1 (t L : Int) : Bool :=
  decide (k100 t L = 1) && decide (t <= L - 1 * (11 * t - 1)) && decide (L - 1 * (11 * t - 1) <= m100 t + 1 + t)
def clauseE_b1_r2 (t L : Int) : Bool :=
  decide (k100 t L = 1) && decide (2 * t <= L - 1 * (11 * t - 1)) && decide (L - 1 * (11 * t - 1) <= m100 t + 1 + 2 * t)
def clauseE_b1_r3 (t L : Int) : Bool :=
  decide (k100 t L = 1) && decide (3 * t <= L - 1 * (11 * t - 1)) && decide (L - 1 * (11 * t - 1) <= m100 t + 1 + 3 * t)

def clauseW_b1_r1 (t L : Int) : Bool :=
  decide (k100 t L = 1) && decide (t <= L - 1 * (11 * t - 1)) && decide (L - 1 * (11 * t - 1) <= m100 t + 1 + t)
def clauseW_b1_r2 (t L : Int) : Bool :=
  decide (k100 t L = 1) && decide (2 * t <= L - 1 * (11 * t - 1)) && decide (L - 1 * (11 * t - 1) <= m100 t + 1 + 2 * t)
def clauseW_b1_r3 (t L : Int) : Bool :=
  decide (k100 t L = 1) && decide (3 * t <= L - 1 * (11 * t - 1)) && decide (L - 1 * (11 * t - 1) <= m100 t + 1 + 3 * t)

def clauseN_b1_r2 (t L : Int) : Bool :=
  decide (k100 t L = 1) && decide (2 * t <= L - 1 * (11 * t - 1)) && decide (L - 1 * (11 * t - 1) <= m100 t + 1 + 2 * t)
def clauseN_b1_r3 (t L : Int) : Bool :=
  decide (k100 t L = 1) && decide (3 * t <= L - 1 * (11 * t - 1)) && decide (L - 1 * (11 * t - 1) <= m100 t + 1 + 3 * t)
def clauseN_b1_r4 (t L : Int) : Bool :=
  decide (k100 t L = 1) && decide (4 * t <= L - 1 * (11 * t - 1)) && decide (L - 1 * (11 * t - 1) <= m100 t + 1 + 4 * t)

def clauseS_b1_r2 (t L : Int) : Bool :=
  decide (k100 t L = 1) && decide (2 * t <= L - 1 * (11 * t - 1)) && decide (L - 1 * (11 * t - 1) <= m100 t + 1 + 2 * t)
def clauseS_b1_r3 (t L : Int) : Bool :=
  decide (k100 t L = 1) && decide (3 * t <= L - 1 * (11 * t - 1)) && decide (L - 1 * (11 * t - 1) <= m100 t + 1 + 3 * t)
def clauseS_b1_r4 (t L : Int) : Bool :=
  decide (k100 t L = 1) && decide (4 * t <= L - 1 * (11 * t - 1)) && decide (L - 1 * (11 * t - 1) <= m100 t + 1 + 4 * t)

def eastClauses100 (t L : Int) : List Bool :=
  [clauseE_b1_r1 t L, clauseE_b1_r2 t L, clauseE_b1_r3 t L]
def northClauses100 (t L : Int) : List Bool :=
  [clauseN_b1_r2 t L, clauseN_b1_r3 t L, clauseN_b1_r4 t L]
def westClauses100 (t L : Int) : List Bool :=
  [clauseW_b1_r1 t L, clauseW_b1_r2 t L, clauseW_b1_r3 t L]
def southClauses100 (t L : Int) : List Bool :=
  [clauseS_b1_r2 t L, clauseS_b1_r3 t L, clauseS_b1_r4 t L]

def pred100 (t L : Int) : Direction -> Prop
  | .east => (eastClauses100 t L).any id = true
  | .north => (northClauses100 t L).any id = true
  | .west => (westClauses100 t L).any id = true
  | .south => (southClauses100 t L).any id = true

/-- Clause counts per heading (these are the *lengths* of the prefix clause
lists; NOT a completeness claim). -/
def eastClauseCount100 : Nat := (eastClauses100 0 0).length
def northClauseCount100 : Nat := (northClauses100 0 0).length
def westClauseCount100 : Nat := (westClauses100 0 0).length
def southClauseCount100 : Nat := (southClauses100 0 0).length

/-- COUNTING ONLY: the four prefix clause lists have 3 + 3 + 3 + 3 = 12 clauses
in total.  This is a count of the clauses declared above, NOT a statement that
the reachable-state table is complete. -/
theorem pred100_clause_count :
    eastClauseCount100 + northClauseCount100 + westClauseCount100 + southClauseCount100 = 12 := by
  decide

/-- COUNTING ONLY: the number of `case100_*` single-step class lemmas proved in
this file (E r1-r3, W r1-r3, N r2-r4, S r2-r4) is 12, i.e. the sum of the four
prefix clause-list lengths.  This counts the lemmas declared above; it is NOT a
claim that the q = 10 reachable-state table is complete (the table is a
band-1-only prefix). -/
theorem caseI100_clause_count :
    eastClauseCount100 + northClauseCount100 + westClauseCount100 + southClauseCount100 = 12 := by
  decide

/-! ## 4. The 12 prefix run-reduction lemmas `case100_<D>_b1_r<j>` -/

/-- case100_E_b1_r1. -/
theorem case100_E_b1_r1 {t L : Int} {c : Bool}
    (ht : 4 <= t) (hk : k100 t L = 1)
    (h1 : t <= L - 1 * (11 * t - 1)) (h2 : L - 1 * (11 * t - 1) <= m100 t + 1 + t) :
    phi100 t (succPQ (a100 t) (b100 t) (L, .east) c).1 =
      addPoint (phi100 t L) (u34 (turn c .east)) := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hmge : 0 <= m100 t := m100_nonneg ht
  obtain ⟨ze, hme⟩ := m100_even (t := t)
  cases c with
  | false =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .east) false = (L + -(11 * t - 1), .south) := rfl
      rw [hsuc]
      have hk' : k100 t (L + -(11 * t - 1)) = 0 := k100_r0 (t := t) (L := L + -(11 * t - 1)) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + -(11 * t - 1)) = (L + -(11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi100_reduce (t := t) (L := L + -(11 * t - 1)) (k := 0) (o := L + -(11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r1 (t := t) (k := 0) (o := L + -(11 * t - 1)) ht (by omega) (by omega),
          c100_r1 (t := t) (k := 0) (o := L + -(11 * t - 1)) ht (by omega) (by omega),
          X100_r1 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r1 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega
  | true =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .east) true = (L + (11 * t - 1), .north) := rfl
      rw [hsuc]
      have hk' : k100 t (L + (11 * t - 1)) = 2 := k100_r2 (t := t) (L := L + (11 * t - 1)) (by omega) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + (11 * t - 1)) = (L + (11 * t - 1) - 2 * (11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [phi100_reduce (t := t) (L := L + (11 * t - 1)) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r1 (t := t) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          c100_r1 (t := t) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          X100_r1 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r1 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega

/-- case100_E_b1_r2. -/
theorem case100_E_b1_r2 {t L : Int} {c : Bool}
    (ht : 4 <= t) (hk : k100 t L = 1)
    (h1 : 2 * t <= L - 1 * (11 * t - 1)) (h2 : L - 1 * (11 * t - 1) <= m100 t + 1 + 2 * t) :
    phi100 t (succPQ (a100 t) (b100 t) (L, .east) c).1 =
      addPoint (phi100 t L) (u34 (turn c .east)) := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hmge : 0 <= m100 t := m100_nonneg ht
  obtain ⟨ze, hme⟩ := m100_even (t := t)
  cases c with
  | false =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .east) false = (L + -(11 * t - 1), .south) := rfl
      rw [hsuc]
      have hk' : k100 t (L + -(11 * t - 1)) = 0 := k100_r0 (t := t) (L := L + -(11 * t - 1)) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + -(11 * t - 1)) = (L + -(11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi100_reduce (t := t) (L := L + -(11 * t - 1)) (k := 0) (o := L + -(11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r2 (t := t) (k := 0) (o := L + -(11 * t - 1)) ht (by omega) (by omega),
          c100_r2 (t := t) (k := 0) (o := L + -(11 * t - 1)) ht (by omega) (by omega),
          X100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega
  | true =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .east) true = (L + (11 * t - 1), .north) := rfl
      rw [hsuc]
      have hk' : k100 t (L + (11 * t - 1)) = 2 := k100_r2 (t := t) (L := L + (11 * t - 1)) (by omega) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + (11 * t - 1)) = (L + (11 * t - 1) - 2 * (11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [phi100_reduce (t := t) (L := L + (11 * t - 1)) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r2 (t := t) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          c100_r2 (t := t) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          X100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega

/-- case100_E_b1_r3. -/
theorem case100_E_b1_r3 {t L : Int} {c : Bool}
    (ht : 4 <= t) (hk : k100 t L = 1)
    (h1 : 3 * t <= L - 1 * (11 * t - 1)) (h2 : L - 1 * (11 * t - 1) <= m100 t + 1 + 3 * t) :
    phi100 t (succPQ (a100 t) (b100 t) (L, .east) c).1 =
      addPoint (phi100 t L) (u34 (turn c .east)) := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hmge : 0 <= m100 t := m100_nonneg ht
  obtain ⟨ze, hme⟩ := m100_even (t := t)
  cases c with
  | false =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .east) false = (L + -(11 * t - 1), .south) := rfl
      rw [hsuc]
      have hk' : k100 t (L + -(11 * t - 1)) = 0 := k100_r0 (t := t) (L := L + -(11 * t - 1)) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + -(11 * t - 1)) = (L + -(11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi100_reduce (t := t) (L := L + -(11 * t - 1)) (k := 0) (o := L + -(11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r3 (t := t) (k := 0) (o := L + -(11 * t - 1)) ht (by omega) (by omega),
          c100_r3 (t := t) (k := 0) (o := L + -(11 * t - 1)) ht (by omega) (by omega),
          X100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega
  | true =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .east) true = (L + (11 * t - 1), .north) := rfl
      rw [hsuc]
      have hk' : k100 t (L + (11 * t - 1)) = 2 := k100_r2 (t := t) (L := L + (11 * t - 1)) (by omega) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + (11 * t - 1)) = (L + (11 * t - 1) - 2 * (11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [phi100_reduce (t := t) (L := L + (11 * t - 1)) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r3 (t := t) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          c100_r3 (t := t) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          X100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega

/-- case100_W_b1_r1. -/
theorem case100_W_b1_r1 {t L : Int} {c : Bool}
    (ht : 4 <= t) (hk : k100 t L = 1)
    (h1 : t <= L - 1 * (11 * t - 1)) (h2 : L - 1 * (11 * t - 1) <= m100 t + 1 + t) :
    phi100 t (succPQ (a100 t) (b100 t) (L, .west) c).1 =
      addPoint (phi100 t L) (u34 (turn c .west)) := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hmge : 0 <= m100 t := m100_nonneg ht
  obtain ⟨ze, hme⟩ := m100_even (t := t)
  cases c with
  | false =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .west) false = (L + (11 * t - 1), .north) := rfl
      rw [hsuc]
      have hk' : k100 t (L + (11 * t - 1)) = 2 := k100_r2 (t := t) (L := L + (11 * t - 1)) (by omega) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + (11 * t - 1)) = (L + (11 * t - 1) - 2 * (11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi100_reduce (t := t) (L := L + (11 * t - 1)) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r1 (t := t) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          c100_r1 (t := t) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          X100_r1 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r1 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega
  | true =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .west) true = (L + -(11 * t - 1), .south) := rfl
      rw [hsuc]
      have hk' : k100 t (L + -(11 * t - 1)) = 0 := k100_r0 (t := t) (L := L + -(11 * t - 1)) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + -(11 * t - 1)) = (L + -(11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [phi100_reduce (t := t) (L := L + -(11 * t - 1)) (k := 0) (o := L + -(11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r1 (t := t) (k := 0) (o := L + -(11 * t - 1)) ht (by omega) (by omega),
          c100_r1 (t := t) (k := 0) (o := L + -(11 * t - 1)) ht (by omega) (by omega),
          X100_r1 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r1 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega

/-- case100_W_b1_r2. -/
theorem case100_W_b1_r2 {t L : Int} {c : Bool}
    (ht : 4 <= t) (hk : k100 t L = 1)
    (h1 : 2 * t <= L - 1 * (11 * t - 1)) (h2 : L - 1 * (11 * t - 1) <= m100 t + 1 + 2 * t) :
    phi100 t (succPQ (a100 t) (b100 t) (L, .west) c).1 =
      addPoint (phi100 t L) (u34 (turn c .west)) := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hmge : 0 <= m100 t := m100_nonneg ht
  obtain ⟨ze, hme⟩ := m100_even (t := t)
  cases c with
  | false =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .west) false = (L + (11 * t - 1), .north) := rfl
      rw [hsuc]
      have hk' : k100 t (L + (11 * t - 1)) = 2 := k100_r2 (t := t) (L := L + (11 * t - 1)) (by omega) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + (11 * t - 1)) = (L + (11 * t - 1) - 2 * (11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi100_reduce (t := t) (L := L + (11 * t - 1)) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r2 (t := t) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          c100_r2 (t := t) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          X100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega
  | true =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .west) true = (L + -(11 * t - 1), .south) := rfl
      rw [hsuc]
      have hk' : k100 t (L + -(11 * t - 1)) = 0 := k100_r0 (t := t) (L := L + -(11 * t - 1)) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + -(11 * t - 1)) = (L + -(11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [phi100_reduce (t := t) (L := L + -(11 * t - 1)) (k := 0) (o := L + -(11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r2 (t := t) (k := 0) (o := L + -(11 * t - 1)) ht (by omega) (by omega),
          c100_r2 (t := t) (k := 0) (o := L + -(11 * t - 1)) ht (by omega) (by omega),
          X100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega

/-- case100_W_b1_r3. -/
theorem case100_W_b1_r3 {t L : Int} {c : Bool}
    (ht : 4 <= t) (hk : k100 t L = 1)
    (h1 : 3 * t <= L - 1 * (11 * t - 1)) (h2 : L - 1 * (11 * t - 1) <= m100 t + 1 + 3 * t) :
    phi100 t (succPQ (a100 t) (b100 t) (L, .west) c).1 =
      addPoint (phi100 t L) (u34 (turn c .west)) := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hmge : 0 <= m100 t := m100_nonneg ht
  obtain ⟨ze, hme⟩ := m100_even (t := t)
  cases c with
  | false =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .west) false = (L + (11 * t - 1), .north) := rfl
      rw [hsuc]
      have hk' : k100 t (L + (11 * t - 1)) = 2 := k100_r2 (t := t) (L := L + (11 * t - 1)) (by omega) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + (11 * t - 1)) = (L + (11 * t - 1) - 2 * (11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi100_reduce (t := t) (L := L + (11 * t - 1)) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r3 (t := t) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          c100_r3 (t := t) (k := 2) (o := L + (11 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          X100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega
  | true =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .west) true = (L + -(11 * t - 1), .south) := rfl
      rw [hsuc]
      have hk' : k100 t (L + -(11 * t - 1)) = 0 := k100_r0 (t := t) (L := L + -(11 * t - 1)) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + -(11 * t - 1)) = (L + -(11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [phi100_reduce (t := t) (L := L + -(11 * t - 1)) (k := 0) (o := L + -(11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r3 (t := t) (k := 0) (o := L + -(11 * t - 1)) ht (by omega) (by omega),
          c100_r3 (t := t) (k := 0) (o := L + -(11 * t - 1)) ht (by omega) (by omega),
          X100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega

/-- case100_N_b1_r2. -/
theorem case100_N_b1_r2 {t L : Int} {c : Bool}
    (ht : 4 <= t) (hk : k100 t L = 1)
    (h1 : 2 * t <= L - 1 * (11 * t - 1)) (h2 : L - 1 * (11 * t - 1) <= m100 t + 1 + 2 * t) :
    phi100 t (succPQ (a100 t) (b100 t) (L, .north) c).1 =
      addPoint (phi100 t L) (u34 (turn c .north)) := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hmge : 0 <= m100 t := m100_nonneg ht
  obtain ⟨ze, hme⟩ := m100_even (t := t)
  cases c with
  | false =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .north) false = (L + (12 * t - 1), .east) := rfl
      rw [hsuc]
      have hk' : k100 t (L + (12 * t - 1)) = 2 := k100_r2 (t := t) (L := L + (12 * t - 1)) (by omega) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + (12 * t - 1)) = (L + (12 * t - 1) - 2 * (11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [phi100_reduce (t := t) (L := L + (12 * t - 1)) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r3 (t := t) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          c100_r3 (t := t) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          X100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega
  | true =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .north) true = (L + -(12 * t - 1), .west) := rfl
      rw [hsuc]
      have hk' : k100 t (L + -(12 * t - 1)) = 0 := k100_r0 (t := t) (L := L + -(12 * t - 1)) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + -(12 * t - 1)) = (L + -(12 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi100_reduce (t := t) (L := L + -(12 * t - 1)) (k := 0) (o := L + -(12 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r1 (t := t) (k := 0) (o := L + -(12 * t - 1)) ht (by omega) (by omega),
          c100_r1 (t := t) (k := 0) (o := L + -(12 * t - 1)) ht (by omega) (by omega),
          X100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega

/-- case100_N_b1_r3. -/
theorem case100_N_b1_r3 {t L : Int} {c : Bool}
    (ht : 4 <= t) (hk : k100 t L = 1)
    (h1 : 3 * t <= L - 1 * (11 * t - 1)) (h2 : L - 1 * (11 * t - 1) <= m100 t + 1 + 3 * t) :
    phi100 t (succPQ (a100 t) (b100 t) (L, .north) c).1 =
      addPoint (phi100 t L) (u34 (turn c .north)) := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hmge : 0 <= m100 t := m100_nonneg ht
  obtain ⟨ze, hme⟩ := m100_even (t := t)
  cases c with
  | false =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .north) false = (L + (12 * t - 1), .east) := rfl
      rw [hsuc]
      have hk' : k100 t (L + (12 * t - 1)) = 2 := k100_r2 (t := t) (L := L + (12 * t - 1)) (by omega) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + (12 * t - 1)) = (L + (12 * t - 1) - 2 * (11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [phi100_reduce (t := t) (L := L + (12 * t - 1)) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r4 (t := t) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          c100_r4 (t := t) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          X100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega
  | true =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .north) true = (L + -(12 * t - 1), .west) := rfl
      rw [hsuc]
      have hk' : k100 t (L + -(12 * t - 1)) = 0 := k100_r0 (t := t) (L := L + -(12 * t - 1)) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + -(12 * t - 1)) = (L + -(12 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi100_reduce (t := t) (L := L + -(12 * t - 1)) (k := 0) (o := L + -(12 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r2 (t := t) (k := 0) (o := L + -(12 * t - 1)) ht (by omega) (by omega),
          c100_r2 (t := t) (k := 0) (o := L + -(12 * t - 1)) ht (by omega) (by omega),
          X100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega

/-- case100_N_b1_r4. -/
theorem case100_N_b1_r4 {t L : Int} {c : Bool}
    (ht : 4 <= t) (hk : k100 t L = 1)
    (h1 : 4 * t <= L - 1 * (11 * t - 1)) (h2 : L - 1 * (11 * t - 1) <= m100 t + 1 + 4 * t) :
    phi100 t (succPQ (a100 t) (b100 t) (L, .north) c).1 =
      addPoint (phi100 t L) (u34 (turn c .north)) := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hmge : 0 <= m100 t := m100_nonneg ht
  obtain ⟨ze, hme⟩ := m100_even (t := t)
  cases c with
  | false =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .north) false = (L + (12 * t - 1), .east) := rfl
      rw [hsuc]
      have hk' : k100 t (L + (12 * t - 1)) = 2 := k100_r2 (t := t) (L := L + (12 * t - 1)) (by omega) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + (12 * t - 1)) = (L + (12 * t - 1) - 2 * (11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [phi100_reduce (t := t) (L := L + (12 * t - 1)) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r5 (t := t) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          c100_r5 (t := t) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          X100_r4 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r4 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega
  | true =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .north) true = (L + -(12 * t - 1), .west) := rfl
      rw [hsuc]
      have hk' : k100 t (L + -(12 * t - 1)) = 0 := k100_r0 (t := t) (L := L + -(12 * t - 1)) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + -(12 * t - 1)) = (L + -(12 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi100_reduce (t := t) (L := L + -(12 * t - 1)) (k := 0) (o := L + -(12 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r3 (t := t) (k := 0) (o := L + -(12 * t - 1)) ht (by omega) (by omega),
          c100_r3 (t := t) (k := 0) (o := L + -(12 * t - 1)) ht (by omega) (by omega),
          X100_r4 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r4 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega

/-- case100_S_b1_r2. -/
theorem case100_S_b1_r2 {t L : Int} {c : Bool}
    (ht : 4 <= t) (hk : k100 t L = 1)
    (h1 : 2 * t <= L - 1 * (11 * t - 1)) (h2 : L - 1 * (11 * t - 1) <= m100 t + 1 + 2 * t) :
    phi100 t (succPQ (a100 t) (b100 t) (L, .south) c).1 =
      addPoint (phi100 t L) (u34 (turn c .south)) := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hmge : 0 <= m100 t := m100_nonneg ht
  obtain ⟨ze, hme⟩ := m100_even (t := t)
  cases c with
  | false =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .south) false = (L + -(12 * t - 1), .west) := rfl
      rw [hsuc]
      have hk' : k100 t (L + -(12 * t - 1)) = 0 := k100_r0 (t := t) (L := L + -(12 * t - 1)) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + -(12 * t - 1)) = (L + -(12 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [phi100_reduce (t := t) (L := L + -(12 * t - 1)) (k := 0) (o := L + -(12 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r1 (t := t) (k := 0) (o := L + -(12 * t - 1)) ht (by omega) (by omega),
          c100_r1 (t := t) (k := 0) (o := L + -(12 * t - 1)) ht (by omega) (by omega),
          X100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega
  | true =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .south) true = (L + (12 * t - 1), .east) := rfl
      rw [hsuc]
      have hk' : k100 t (L + (12 * t - 1)) = 2 := k100_r2 (t := t) (L := L + (12 * t - 1)) (by omega) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + (12 * t - 1)) = (L + (12 * t - 1) - 2 * (11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi100_reduce (t := t) (L := L + (12 * t - 1)) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r3 (t := t) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          c100_r3 (t := t) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          X100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r2 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega

/-- case100_S_b1_r3. -/
theorem case100_S_b1_r3 {t L : Int} {c : Bool}
    (ht : 4 <= t) (hk : k100 t L = 1)
    (h1 : 3 * t <= L - 1 * (11 * t - 1)) (h2 : L - 1 * (11 * t - 1) <= m100 t + 1 + 3 * t) :
    phi100 t (succPQ (a100 t) (b100 t) (L, .south) c).1 =
      addPoint (phi100 t L) (u34 (turn c .south)) := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hmge : 0 <= m100 t := m100_nonneg ht
  obtain ⟨ze, hme⟩ := m100_even (t := t)
  cases c with
  | false =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .south) false = (L + -(12 * t - 1), .west) := rfl
      rw [hsuc]
      have hk' : k100 t (L + -(12 * t - 1)) = 0 := k100_r0 (t := t) (L := L + -(12 * t - 1)) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + -(12 * t - 1)) = (L + -(12 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [phi100_reduce (t := t) (L := L + -(12 * t - 1)) (k := 0) (o := L + -(12 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r2 (t := t) (k := 0) (o := L + -(12 * t - 1)) ht (by omega) (by omega),
          c100_r2 (t := t) (k := 0) (o := L + -(12 * t - 1)) ht (by omega) (by omega),
          X100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega
  | true =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .south) true = (L + (12 * t - 1), .east) := rfl
      rw [hsuc]
      have hk' : k100 t (L + (12 * t - 1)) = 2 := k100_r2 (t := t) (L := L + (12 * t - 1)) (by omega) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + (12 * t - 1)) = (L + (12 * t - 1) - 2 * (11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi100_reduce (t := t) (L := L + (12 * t - 1)) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r4 (t := t) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          c100_r4 (t := t) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          X100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r3 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega

/-- case100_S_b1_r4. -/
theorem case100_S_b1_r4 {t L : Int} {c : Bool}
    (ht : 4 <= t) (hk : k100 t L = 1)
    (h1 : 4 * t <= L - 1 * (11 * t - 1)) (h2 : L - 1 * (11 * t - 1) <= m100 t + 1 + 4 * t) :
    phi100 t (succPQ (a100 t) (b100 t) (L, .south) c).1 =
      addPoint (phi100 t L) (u34 (turn c .south)) := by
  have hmle : m100 t <= t - 3 := m100_le ht
  have hmge : 0 <= m100 t := m100_nonneg ht
  obtain ⟨ze, hme⟩ := m100_even (t := t)
  cases c with
  | false =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .south) false = (L + -(12 * t - 1), .west) := rfl
      rw [hsuc]
      have hk' : k100 t (L + -(12 * t - 1)) = 0 := k100_r0 (t := t) (L := L + -(12 * t - 1)) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + -(12 * t - 1)) = (L + -(12 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [phi100_reduce (t := t) (L := L + -(12 * t - 1)) (k := 0) (o := L + -(12 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r3 (t := t) (k := 0) (o := L + -(12 * t - 1)) ht (by omega) (by omega),
          c100_r3 (t := t) (k := 0) (o := L + -(12 * t - 1)) ht (by omega) (by omega),
          X100_r4 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r4 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega
  | true =>
      have hsuc : succPQ (a100 t) (b100 t) (L, .south) true = (L + (12 * t - 1), .east) := rfl
      rw [hsuc]
      have hk' : k100 t (L + (12 * t - 1)) = 2 := k100_r2 (t := t) (L := L + (12 * t - 1)) (by omega) (by omega) (by omega)
      have ho : o100 t L = (L - 1 * (11 * t - 1)) := by simp [o100, hk, b100]
      have ho' : o100 t (L + (12 * t - 1)) = (L + (12 * t - 1) - 2 * (11 * t - 1)) := by simp [o100, hk', b100]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi100_reduce (t := t) (L := L + (12 * t - 1)) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) hk' ho',
          phi100_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (11 * t - 1)) hk ho]
      rw [X100_r5 (t := t) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          c100_r5 (t := t) (k := 2) (o := L + (12 * t - 1) - 2 * (11 * t - 1)) ht (by omega) (by omega),
          X100_r4 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          c100_r4 (t := t) (k := 1) (o := L - 1 * (11 * t - 1)) ht h1 h2,
          hu]
      simp only [b100, a100, addPoint]
      apply Prod.ext <;> omega


/-! ## 5. OPEN: the full single-step closure (not proved in this prefix) -/

/-- OPEN (twentieth family, q = 10): the universal single-step closure.  Every
legal, reachable state steps to a reachable state and `phi100` advances by the
unit displacement of the successor heading.  Only the 12 prefix classes above
are closed; this full statement remains to be proved.  族 20 未证明，禁止计入族账。 -/
def caseI100_step_open : Prop :=
  ∀ {t L : Int} {d : Direction} {c : Bool},
    4 <= t ->
    0 <= (succPQ (a100 t) (b100 t) (L, d) c).1 ->
    (succPQ (a100 t) (b100 t) (L, d) c).1 <= cap100 t ->
    pred100 t L d ->
    pred100 t (succPQ (a100 t) (b100 t) (L, d) c).1 (succPQ (a100 t) (b100 t) (L, d) c).2 /\
      phi100 t (succPQ (a100 t) (b100 t) (L, d) c).1 =
        addPoint (phi100 t L) (u34 (turn c d))

/-- OPEN.  No drift at depth `cap100 t`.  族 20 未证明，禁止计入族账。 -/
def caseI100_no_drift_open : Prop :=
  ∀ {t : Int} {P : Nat} {w : Nat -> Bool} {M : Int} {n0 : Nat} {H : Int},
    4 <= t -> H <= cap100 t ->
    wordTrace w (n0 + P) =
      (addPoint (11 * t - 1, -(12 * t - 1)) (wordPos w n0), (wordTrace w n0).2) ->
    (wordTrace w n0).2 = .east ->
    lvl (12 * t - 1) (11 * t - 1) (wordPos w n0) = M ->
    (∀ m, lvl (12 * t - 1) (11 * t - 1) (wordPos w m) <= M) ->
    (∀ m, M - H <= lvl (12 * t - 1) (11 * t - 1) (wordPos w m)) -> False

/-- OPEN.  The sharp linear excess bound for q = 10.  族 20 未证明，禁止计入族账。 -/
def caseI100_q10_full_linear_excess_open : Prop :=
  ∀ {t : Int} {P : Nat} {w : Nat -> Bool} {M H : Int},
    4 <= t -> ConsistentWord P w -> wordDrift P w = (11 * t - 1, -(12 * t - 1)) ->
    (∃ i, i < P /\ lvl (12 * t - 1) (11 * t - 1) (wordPos w i) = M) ->
    (∀ j, j < P -> lvl (12 * t - 1) (11 * t - 1) (wordPos w j) <= M) ->
    (∀ m, M - H <= lvl (12 * t - 1) (11 * t - 1) (wordPos (repeatWord P w) m)) ->
    34 * t - 4 + 2 * ((t - 1) / 2) <= H

/-! ## 6. Inhabited witness (non-vacuity of the class lemmas) -/

/-- Concrete witness for `case100_E_b1_r1` at (t, L, c) = (4, 47, false).
Family 20: a100 4 = 47, b100 4 = 43, m100 4 = 0, band 1 offset o = 4 in [t, m+1+t].
All four hypotheses hold; the class lemma is therefore non-vacuous.
(TIER: KERNEL, decide on closed numerals.) -/
theorem caseI100_E_b1_r1_witness_ht : (4 : Int) <= (4 : Int) := by
  decide

theorem caseI100_E_b1_r1_witness_hk : k100 (4 : Int) (47 : Int) = 1 := by
  decide

theorem caseI100_E_b1_r1_witness_h1 :
    (4 : Int) <= (47 : Int) - 1 * (11 * (4 : Int) - 1) := by
  decide

theorem caseI100_E_b1_r1_witness_h2 :
    (47 : Int) - 1 * (11 * (4 : Int) - 1) <= m100 (4 : Int) + 1 + (4 : Int) := by
  decide

/-- The hypothesis bundle of `case100_E_b1_r1` is inhabited at (4, 47, false). -/
theorem caseI100_E_b1_r1_inhabited :
    ∃ (t L : Nat) (c : Bool),
      t = 4 /\ L = 47 /\ c = false /\
      (4 : Int) <= (t : Int) /\
      k100 (t : Int) (L : Int) = 1 /\
      (t : Int) <= (L : Int) - 1 * (11 * (t : Int) - 1) /\
      (L : Int) - 1 * (11 * (t : Int) - 1) <= m100 (t : Int) + 1 + (t : Int) := by
  refine ⟨4, 47, false, rfl, rfl, rfl, ?_⟩
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  · decide

/-! ## 7. Axiom audit -/

theorem a100_spec (t : Int) : a100 t = 12 * t - 1 := rfl
theorem b100_spec (t : Int) : b100 t = 11 * t - 1 := rfl
theorem c100_params_spec : c100_params = 12 := rfl

#print axioms phi100_reduce
#print axioms k100_r0
#print axioms k100_r1
#print axioms k100_r2
#print axioms k100_r3
#print axioms m100_nonneg
#print axioms m100_le
#print axioms m100_even
#print axioms X100_low
#print axioms c100_low
#print axioms X100_r1
#print axioms c100_r1
#print axioms X100_r2
#print axioms c100_r2
#print axioms X100_r3
#print axioms c100_r3
#print axioms X100_r4
#print axioms c100_r4
#print axioms X100_r5
#print axioms c100_r5
#print axioms pred100_clause_count
#print axioms caseI100_clause_count
#print axioms caseI100_E_b1_r1_witness_ht
#print axioms caseI100_E_b1_r1_witness_hk
#print axioms caseI100_E_b1_r1_witness_h1
#print axioms caseI100_E_b1_r1_witness_h2
#print axioms caseI100_E_b1_r1_inhabited
#print axioms case100_E_b1_r1
#print axioms case100_E_b1_r2
#print axioms case100_E_b1_r3
#print axioms case100_W_b1_r1
#print axioms case100_W_b1_r2
#print axioms case100_W_b1_r3
#print axioms case100_N_b1_r2
#print axioms case100_N_b1_r3
#print axioms case100_N_b1_r4
#print axioms case100_S_b1_r2
#print axioms case100_S_b1_r3
#print axioms case100_S_b1_r4
#print axioms a100_spec
#print axioms b100_spec
#print axioms c100_params_spec

end CaseI100
end LangtonsAnt
