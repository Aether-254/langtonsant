/-
CaseI99Family19Q9ClauseTable.lean -- Round 35, lane P5, Front D (single owned file).

    *** LANE RESULT: FAMILY 19 (q = 9) FULL CLAUSE TABLE BY MECHANICAL
        EXTRAPOLATION OF THE FAMILY-17 (q = 7) FULL TABLE `pred90` ***

    FAMILY IDENTIFICATION (verbatim ladder, verified against CaseI96/CaseI98)
    -----------------------------------------------------------------------
    Ladder rule (FamilyLadderRegistry, c = n - 8): the n-th family is
    (a, b) = (c*t - 1, (c-1)*t - 1),  q = c - 2.
    Fam17 (c = 9) = (9t-1, 8t-1); Fam18 (c = 10) = (10t-1, 9t-1);
    Fam19 (c = 11) = (11t-1, 10t-1).  Hence this file's object is

        NINETEENTH family,  q = 9 :  (a, b) = (11t - 1, 10t - 1),  t >= 4,
        r = b - q*t = t - 1.

    WHAT THIS FILE IS / IS NOT
    --------------------------
    The WHOLE table (bands 0..3) is the MECHANICAL extrapolation of the
    family-17 (q = 7) full table `pred90` (CaseI90SeventeenthFamilyExtend.lean):
    every `8*t-1` -> `10*t-1`, every `9*t-1` -> `11*t-1`, runs extended from 7
    to 9, and every parity / lower-bound / boundary convention carried over
    VERBATIM.  Band 1 of this fine (parity-resolved) table -- 40 clauses across
    the four headings -- is the parity-refinement of the CaseI98/CaseI96 12-clause
    coarse band-1 prefix (each coarse class splits into two parity classes and the
    coarse lower bound `j*t ≤ o` relaxes to the fine `j*t - 1 ≤ o`); ALL 40 fine
    band-1 clauses hold at t = 4, consistent with CaseI98's `pred98_clause_count
    = 12` all-t=4 finding.  Bands 0, 2, 3 are filled in by the same extrapolation.
    This is a CANDIDATE table: it is NOT BFS-cross-checked (that is a separate
    evidence layer, out of scope for this one-file lane), so it is COUNTING, NOT
    COMPLETENESS.  Family 19 is NOT proved; this file enters no family ledger.

    Each of the 88 clauses carries a KERNEL `decide` inhabitant witness
    `∃ t L, clause t L = true` with t ∈ {4, 5} (t = 4 for 86 clauses, t = 5
    for exactly the two clauses that are empty at t = 4 -- see below).

    THE GENUINE, KERNEL-VERIFIED `t = 5` PHENOMENON
    ------------------------------------------------
    Two of the 88 mechanically-extrapolated clauses are EMPTY at t = 4 and
    first inhabited at t = 5:

        N_b3_B : k = 3 ∧ t ≤ o ∧ o ≤ t + m ∧ (o + t) % 2 = 1
                 at t = 4 (m = 0) this forces o = 4 and (4 + 4) % 2 = 0 ≠ 1,
                 i.e. NO witness; at t = 5 (m = 2) it is inhabited at o = 6.
        W_b2   : k = 2 ∧ 0 ≤ o ∧ o ≤ m - 1 ∧ o % 2 = 1
                 at t = 4 (m = 0) this forces 0 ≤ o ≤ -1, i.e. NO witness;
                 at t = 5 (m = 2) it is inhabited at o = 1.

    Hence the decidable predicate `ci99AllClausesHold` satisfies
    `ci99_all_hold_5` (all 88 hold at t = 5) and `ci99_not_all_hold_4`
    (not all hold at t = 4): the minimal t over the family domain {t ≥ 4} is
    t = 5.  This is a KERNEL fact about the MECHANICALLY-EXTRAPOLATED table,
    not a completeness theorem for family 19.

    TRUST BOUNDARY
    --------------
    Pure kernel: no `sorry`, no `axiom`, no `native_decide`, no
    `Lean.ofReduceBool`, no `opaque`, no `unsafe`, no `implemented_by`, no
    `private theorem`.  `decide` is used only on closed clause-count / witness
    numerals and the closed `m99 4 = 0`; `omega` rests only on the repository-
    wide allowed set {propext, Quot.sound} (Classical.choice: 0).

## What this does NOT license
- Family 19 (q = 9, (11t-1, 10t-1)) is NOT proved.  族 19 未证明，禁止计入族账。
- `ci99_clause_count = 88` and `ci99_t4_inhabited_count = 86` are COUNTING,
  NOT COMPLETENESS: the table is a mechanical extrapolation, not BFS-verified.
- `cap99 = 31t - 3 + m` is BFS-derived evidence, not a theorem.
- No `def : Prop` in this file is ever asserted or wrapped as `:= True`.

Gate:

  cd /root/langtonsant && export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d" && /usr/local/bin/lean -M1536 -DwarningAsError=true scratch-codex/persist-d/CaseI99Family19Q9ClauseTable.lean
-/

import Structural34Q1

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace CaseI99

open Structural29 Structural30 Structural31 Structural32 Structural33Pot Structural34Q1

/-! ## 1. Parameters, band function, and offset (identical to CaseI98) -/

def a99 (t : Int) : Int := 11 * t - 1
def b99 (t : Int) : Int := 10 * t - 1
def m99 (t : Int) : Int := 2 * ((t - 1) / 2) - 2
def cap99 (t : Int) : Int := 31 * t - 3 + m99 t
def k99 (t L : Int) : Int :=
  if L ≤ 10 * t - 2 then 0
  else if L ≤ 20 * t - 3 then 1
  else if L ≤ 30 * t - 4 then 2
  else 3

theorem a99_spec (t : Int) : a99 t = 11 * t - 1 := rfl
theorem b99_spec (t : Int) : b99 t = 10 * t - 1 := rfl
theorem cap99_spec (t : Int) : cap99 t = 31 * t - 3 + m99 t := rfl
theorem m99_4 : m99 4 = 0 := by decide

/-! ## 2. The 88 mechanically-extrapolated clauses (bands 0..3) -/

def clauseE_b1_r1 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ t ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 1 * t ∧ (L - 1 * (10 * t - 1) + 1 * t) % 2 = 0)

def clauseE_b1_r2 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 2 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 2 * t ∧ (L - 1 * (10 * t - 1) + 2 * t) % 2 = 0)

def clauseE_b1_r3 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 3 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 3 * t ∧ (L - 1 * (10 * t - 1) + 3 * t) % 2 = 0)

def clauseE_b1_r4 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 4 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 4 * t ∧ (L - 1 * (10 * t - 1) + 4 * t) % 2 = 0)

def clauseE_b1_r5 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 5 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 5 * t ∧ (L - 1 * (10 * t - 1) + 5 * t) % 2 = 0)

def clauseE_b1_r6 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 6 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 6 * t ∧ (L - 1 * (10 * t - 1) + 6 * t) % 2 = 0)

def clauseE_b1_r7 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 7 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 7 * t ∧ (L - 1 * (10 * t - 1) + 7 * t) % 2 = 0)

def clauseE_b1_r8 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 8 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 8 * t ∧ (L - 1 * (10 * t - 1) + 8 * t) % 2 = 0)

def clauseE_b1_r9 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 9 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 9 * t ∧ (L - 1 * (10 * t - 1) + 9 * t) % 2 = 0)

def clauseE_b2_A (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 0 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 ∧ (L - 2 * (10 * t - 1) + 0 * t) % 2 = 1)

def clauseE_b2_r1 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ t ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 1 * t ∧ (L - 2 * (10 * t - 1) + 1 * t) % 2 = 1)

def clauseE_b2_r2 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 2 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 2 * t ∧ (L - 2 * (10 * t - 1) + 2 * t) % 2 = 1)

def clauseE_b2_r3 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 3 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 3 * t ∧ (L - 2 * (10 * t - 1) + 3 * t) % 2 = 1)

def clauseE_b2_r4 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 4 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 4 * t ∧ (L - 2 * (10 * t - 1) + 4 * t) % 2 = 1)

def clauseE_b2_r5 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 5 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 5 * t ∧ (L - 2 * (10 * t - 1) + 5 * t) % 2 = 1)

def clauseE_b2_r6 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 6 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 6 * t ∧ (L - 2 * (10 * t - 1) + 6 * t) % 2 = 1)

def clauseE_b2_r7 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 7 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 7 * t ∧ (L - 2 * (10 * t - 1) + 7 * t) % 2 = 1)

def clauseE_b2_r8 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 8 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 8 * t ∧ (L - 2 * (10 * t - 1) + 8 * t) % 2 = 1)

def clauseE_b2_r9 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 9 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 9 * t ∧ (L - 2 * (10 * t - 1) + 9 * t) % 2 = 1)

def clauseE_b3_Am2 (t L : Int) : Bool :=
  decide (k99 t L = 3 ∧ 0 ≤ L - 3 * (10 * t - 1) ∧ L - 3 * (10 * t - 1) ≤ m99 t + 2 ∧ (L - 3 * (10 * t - 1) + 0 * t) % 2 = 0)

def clauseE_b3_B (t L : Int) : Bool :=
  decide (k99 t L = 3 ∧ t ≤ L - 3 * (10 * t - 1) ∧ L - 3 * (10 * t - 1) ≤ t + m99 t ∧ (L - 3 * (10 * t - 1) + 1 * t) % 2 = 0)

def clauseN_b1_A (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 0 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 ∧ (L - 1 * (10 * t - 1) + 0 * t) % 2 = 1)

def clauseN_b1_eq (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ L - 1 * (10 * t - 1) = t - 1)

def clauseN_b1_r1 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ t ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 1 * t ∧ (L - 1 * (10 * t - 1) + 1 * t) % 2 = 1)

def clauseN_b1_r2 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 2 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 2 * t ∧ (L - 1 * (10 * t - 1) + 2 * t) % 2 = 1)

def clauseN_b1_r3 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 3 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 3 * t ∧ (L - 1 * (10 * t - 1) + 3 * t) % 2 = 1)

def clauseN_b1_r4 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 4 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 4 * t ∧ (L - 1 * (10 * t - 1) + 4 * t) % 2 = 1)

def clauseN_b1_r5 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 5 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 5 * t ∧ (L - 1 * (10 * t - 1) + 5 * t) % 2 = 1)

def clauseN_b1_r6 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 6 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 6 * t ∧ (L - 1 * (10 * t - 1) + 6 * t) % 2 = 1)

def clauseN_b1_r7 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 7 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 7 * t ∧ (L - 1 * (10 * t - 1) + 7 * t) % 2 = 1)

def clauseN_b1_r8 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 8 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 8 * t ∧ (L - 1 * (10 * t - 1) + 8 * t) % 2 = 1)

def clauseN_b1_r9 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 9 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 9 * t ∧ (L - 1 * (10 * t - 1) + 9 * t) % 2 = 1)

def clauseN_b2_A (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 0 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 ∧ (L - 2 * (10 * t - 1) + 0 * t) % 2 = 0)

def clauseN_b2_r1 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ t ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 1 * t ∧ (L - 2 * (10 * t - 1) + 1 * t) % 2 = 0)

def clauseN_b2_r2 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 2 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 2 * t ∧ (L - 2 * (10 * t - 1) + 2 * t) % 2 = 0)

def clauseN_b2_r3 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 3 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 3 * t ∧ (L - 2 * (10 * t - 1) + 3 * t) % 2 = 0)

def clauseN_b2_r4 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 4 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 4 * t ∧ (L - 2 * (10 * t - 1) + 4 * t) % 2 = 0)

def clauseN_b2_r5 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 5 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 5 * t ∧ (L - 2 * (10 * t - 1) + 5 * t) % 2 = 0)

def clauseN_b2_r6 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 6 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 6 * t ∧ (L - 2 * (10 * t - 1) + 6 * t) % 2 = 0)

def clauseN_b2_r7 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 7 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 7 * t ∧ (L - 2 * (10 * t - 1) + 7 * t) % 2 = 0)

def clauseN_b2_r8 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 8 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 8 * t ∧ (L - 2 * (10 * t - 1) + 8 * t) % 2 = 0)

def clauseN_b2_r9 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 9 * t - 1 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 9 * t ∧ (L - 2 * (10 * t - 1) + 9 * t) % 2 = 0)

def clauseN_b3_A (t L : Int) : Bool :=
  decide (k99 t L = 3 ∧ 0 ≤ L - 3 * (10 * t - 1) ∧ L - 3 * (10 * t - 1) ≤ m99 t + 1 ∧ (L - 3 * (10 * t - 1) + 0 * t) % 2 = 1)

def clauseN_b3_B (t L : Int) : Bool :=
  decide (k99 t L = 3 ∧ t ≤ L - 3 * (10 * t - 1) ∧ L - 3 * (10 * t - 1) ≤ t + m99 t ∧ (L - 3 * (10 * t - 1) + 1 * t) % 2 = 1)

def clauseW_b0_A (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 0 ≤ L ∧ L ≤ m99 t + 1 ∧ (L + 0 * t) % 2 = 1)

def clauseW_b0_r1 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 1 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 1 * t ∧ (L + 1 * t) % 2 = 1)

def clauseW_b0_r2 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 2 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 2 * t ∧ (L + 2 * t) % 2 = 1)

def clauseW_b0_r3 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 3 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 3 * t ∧ (L + 3 * t) % 2 = 1)

def clauseW_b0_r4 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 4 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 4 * t ∧ (L + 4 * t) % 2 = 1)

def clauseW_b0_r5 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 5 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 5 * t ∧ (L + 5 * t) % 2 = 1)

def clauseW_b0_r6 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 6 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 6 * t ∧ (L + 6 * t) % 2 = 1)

def clauseW_b0_r7 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 7 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 7 * t ∧ (L + 7 * t) % 2 = 1)

def clauseW_b0_r8 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 8 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 8 * t ∧ (L + 8 * t) % 2 = 1)

def clauseW_b0_r9 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 9 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 9 * t ∧ (L + 9 * t) % 2 = 1)

def clauseW_b1_A (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 0 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 ∧ (L - 1 * (10 * t - 1) + 0 * t) % 2 = 0)

def clauseW_b1_r1 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ t ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 1 * t ∧ (L - 1 * (10 * t - 1) + 1 * t) % 2 = 0)

def clauseW_b1_r2 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 2 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 2 * t ∧ (L - 1 * (10 * t - 1) + 2 * t) % 2 = 0)

def clauseW_b1_r3 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 3 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 3 * t ∧ (L - 1 * (10 * t - 1) + 3 * t) % 2 = 0)

def clauseW_b1_r4 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 4 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 4 * t ∧ (L - 1 * (10 * t - 1) + 4 * t) % 2 = 0)

def clauseW_b1_r5 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 5 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 5 * t ∧ (L - 1 * (10 * t - 1) + 5 * t) % 2 = 0)

def clauseW_b1_r6 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 6 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 6 * t ∧ (L - 1 * (10 * t - 1) + 6 * t) % 2 = 0)

def clauseW_b1_r7 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 7 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 7 * t ∧ (L - 1 * (10 * t - 1) + 7 * t) % 2 = 0)

def clauseW_b1_r8 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 8 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 8 * t ∧ (L - 1 * (10 * t - 1) + 8 * t) % 2 = 0)

def clauseW_b1_r9 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 9 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 9 * t ∧ (L - 1 * (10 * t - 1) + 9 * t) % 2 = 0)

def clauseW_b2 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 0 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t - 1 ∧ (L - 2 * (10 * t - 1) + 0 * t) % 2 = 1)

def clauseS_b0_A (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 0 ≤ L ∧ L ≤ m99 t + 1 ∧ (L + 0 * t) % 2 = 0)

def clauseS_b0_r1 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 1 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 1 * t ∧ (L + 1 * t) % 2 = 0)

def clauseS_b0_r2 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 2 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 2 * t ∧ (L + 2 * t) % 2 = 0)

def clauseS_b0_r3 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 3 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 3 * t ∧ (L + 3 * t) % 2 = 0)

def clauseS_b0_r4 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 4 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 4 * t ∧ (L + 4 * t) % 2 = 0)

def clauseS_b0_r5 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 5 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 5 * t ∧ (L + 5 * t) % 2 = 0)

def clauseS_b0_r6 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 6 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 6 * t ∧ (L + 6 * t) % 2 = 0)

def clauseS_b0_r7 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 7 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 7 * t ∧ (L + 7 * t) % 2 = 0)

def clauseS_b0_r8 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 8 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 8 * t ∧ (L + 8 * t) % 2 = 0)

def clauseS_b0_r9 (t L : Int) : Bool :=
  decide (k99 t L = 0 ∧ 9 * t - 1 ≤ L ∧ L ≤ m99 t + 1 + 9 * t ∧ (L + 9 * t) % 2 = 0)

def clauseS_b1_A (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 0 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 ∧ (L - 1 * (10 * t - 1) + 0 * t) % 2 = 1)

def clauseS_b1_r1 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ t ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 1 * t ∧ (L - 1 * (10 * t - 1) + 1 * t) % 2 = 1)

def clauseS_b1_r2 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 2 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 2 * t ∧ (L - 1 * (10 * t - 1) + 2 * t) % 2 = 1)

def clauseS_b1_r3 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 3 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 3 * t ∧ (L - 1 * (10 * t - 1) + 3 * t) % 2 = 1)

def clauseS_b1_r4 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 4 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 4 * t ∧ (L - 1 * (10 * t - 1) + 4 * t) % 2 = 1)

def clauseS_b1_r5 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 5 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 5 * t ∧ (L - 1 * (10 * t - 1) + 5 * t) % 2 = 1)

def clauseS_b1_r6 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 6 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 6 * t ∧ (L - 1 * (10 * t - 1) + 6 * t) % 2 = 1)

def clauseS_b1_r7 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 7 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 7 * t ∧ (L - 1 * (10 * t - 1) + 7 * t) % 2 = 1)

def clauseS_b1_r8 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 8 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 8 * t ∧ (L - 1 * (10 * t - 1) + 8 * t) % 2 = 1)

def clauseS_b1_r9 (t L : Int) : Bool :=
  decide (k99 t L = 1 ∧ 9 * t - 1 ≤ L - 1 * (10 * t - 1) ∧ L - 1 * (10 * t - 1) ≤ m99 t + 1 + 9 * t ∧ (L - 1 * (10 * t - 1) + 9 * t) % 2 = 1)

def clauseS_b2_A (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ 0 ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 ∧ (L - 2 * (10 * t - 1) + 0 * t) % 2 = 0)

def clauseS_b2_eq (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ L - 2 * (10 * t - 1) = m99 t + 2)

def clauseS_b2_r1 (t L : Int) : Bool :=
  decide (k99 t L = 2 ∧ t ≤ L - 2 * (10 * t - 1) ∧ L - 2 * (10 * t - 1) ≤ m99 t + 1 + 1 * t ∧ (L - 2 * (10 * t - 1) + 1 * t) % 2 = 0)

/-! ## 3. Clause lists (grouped by heading) and the flat list -/

def eastClauses99 (t L : Int) : List Bool :=
  [clauseE_b1_r1 t L, clauseE_b1_r2 t L, clauseE_b1_r3 t L, clauseE_b1_r4 t L, clauseE_b1_r5 t L, clauseE_b1_r6 t L, clauseE_b1_r7 t L, clauseE_b1_r8 t L, clauseE_b1_r9 t L, clauseE_b2_A t L, clauseE_b2_r1 t L, clauseE_b2_r2 t L, clauseE_b2_r3 t L, clauseE_b2_r4 t L, clauseE_b2_r5 t L, clauseE_b2_r6 t L, clauseE_b2_r7 t L, clauseE_b2_r8 t L, clauseE_b2_r9 t L, clauseE_b3_Am2 t L, clauseE_b3_B t L]

def northClauses99 (t L : Int) : List Bool :=
  [clauseN_b1_A t L, clauseN_b1_eq t L, clauseN_b1_r1 t L, clauseN_b1_r2 t L, clauseN_b1_r3 t L, clauseN_b1_r4 t L, clauseN_b1_r5 t L, clauseN_b1_r6 t L, clauseN_b1_r7 t L, clauseN_b1_r8 t L, clauseN_b1_r9 t L, clauseN_b2_A t L, clauseN_b2_r1 t L, clauseN_b2_r2 t L, clauseN_b2_r3 t L, clauseN_b2_r4 t L, clauseN_b2_r5 t L, clauseN_b2_r6 t L, clauseN_b2_r7 t L, clauseN_b2_r8 t L, clauseN_b2_r9 t L, clauseN_b3_A t L, clauseN_b3_B t L]

def westClauses99 (t L : Int) : List Bool :=
  [clauseW_b0_A t L, clauseW_b0_r1 t L, clauseW_b0_r2 t L, clauseW_b0_r3 t L, clauseW_b0_r4 t L, clauseW_b0_r5 t L, clauseW_b0_r6 t L, clauseW_b0_r7 t L, clauseW_b0_r8 t L, clauseW_b0_r9 t L, clauseW_b1_A t L, clauseW_b1_r1 t L, clauseW_b1_r2 t L, clauseW_b1_r3 t L, clauseW_b1_r4 t L, clauseW_b1_r5 t L, clauseW_b1_r6 t L, clauseW_b1_r7 t L, clauseW_b1_r8 t L, clauseW_b1_r9 t L, clauseW_b2 t L]

def southClauses99 (t L : Int) : List Bool :=
  [clauseS_b0_A t L, clauseS_b0_r1 t L, clauseS_b0_r2 t L, clauseS_b0_r3 t L, clauseS_b0_r4 t L, clauseS_b0_r5 t L, clauseS_b0_r6 t L, clauseS_b0_r7 t L, clauseS_b0_r8 t L, clauseS_b0_r9 t L, clauseS_b1_A t L, clauseS_b1_r1 t L, clauseS_b1_r2 t L, clauseS_b1_r3 t L, clauseS_b1_r4 t L, clauseS_b1_r5 t L, clauseS_b1_r6 t L, clauseS_b1_r7 t L, clauseS_b1_r8 t L, clauseS_b1_r9 t L, clauseS_b2_A t L, clauseS_b2_eq t L, clauseS_b2_r1 t L]

def allClauses99 (t L : Int) : List Bool :=
  eastClauses99 t L ++ northClauses99 t L ++ westClauses99 t L ++ southClauses99 t L

def allClauseFuns99 (t : Int) : List (Int → Bool) :=
  [clauseE_b1_r1 t, clauseE_b1_r2 t, clauseE_b1_r3 t, clauseE_b1_r4 t, clauseE_b1_r5 t, clauseE_b1_r6 t, clauseE_b1_r7 t, clauseE_b1_r8 t, clauseE_b1_r9 t, clauseE_b2_A t, clauseE_b2_r1 t, clauseE_b2_r2 t, clauseE_b2_r3 t, clauseE_b2_r4 t, clauseE_b2_r5 t, clauseE_b2_r6 t, clauseE_b2_r7 t, clauseE_b2_r8 t, clauseE_b2_r9 t, clauseE_b3_Am2 t, clauseE_b3_B t, clauseN_b1_A t, clauseN_b1_eq t, clauseN_b1_r1 t, clauseN_b1_r2 t, clauseN_b1_r3 t, clauseN_b1_r4 t, clauseN_b1_r5 t, clauseN_b1_r6 t, clauseN_b1_r7 t, clauseN_b1_r8 t, clauseN_b1_r9 t, clauseN_b2_A t, clauseN_b2_r1 t, clauseN_b2_r2 t, clauseN_b2_r3 t, clauseN_b2_r4 t, clauseN_b2_r5 t, clauseN_b2_r6 t, clauseN_b2_r7 t, clauseN_b2_r8 t, clauseN_b2_r9 t, clauseN_b3_A t, clauseN_b3_B t, clauseW_b0_A t, clauseW_b0_r1 t, clauseW_b0_r2 t, clauseW_b0_r3 t, clauseW_b0_r4 t, clauseW_b0_r5 t, clauseW_b0_r6 t, clauseW_b0_r7 t, clauseW_b0_r8 t, clauseW_b0_r9 t, clauseW_b1_A t, clauseW_b1_r1 t, clauseW_b1_r2 t, clauseW_b1_r3 t, clauseW_b1_r4 t, clauseW_b1_r5 t, clauseW_b1_r6 t, clauseW_b1_r7 t, clauseW_b1_r8 t, clauseW_b1_r9 t, clauseW_b2 t, clauseS_b0_A t, clauseS_b0_r1 t, clauseS_b0_r2 t, clauseS_b0_r3 t, clauseS_b0_r4 t, clauseS_b0_r5 t, clauseS_b0_r6 t, clauseS_b0_r7 t, clauseS_b0_r8 t, clauseS_b0_r9 t, clauseS_b1_A t, clauseS_b1_r1 t, clauseS_b1_r2 t, clauseS_b1_r3 t, clauseS_b1_r4 t, clauseS_b1_r5 t, clauseS_b1_r6 t, clauseS_b1_r7 t, clauseS_b1_r8 t, clauseS_b1_r9 t, clauseS_b2_A t, clauseS_b2_eq t, clauseS_b2_r1 t]

def ci99_clause_count : Nat := (allClauses99 0 0).length

theorem ci99_clause_count_eq : ci99_clause_count = 88 := by decide

/-! ## 4. Per-clause inhabitant witnesses (∃ t L, clause = true, t ∈ {4,5}) -/

theorem ci99_E_b1_r1_inhabited : ∃ (t L : Int), clauseE_b1_r1 t L = true :=
  ⟨4, 43, by decide⟩

theorem ci99_E_b1_r2_inhabited : ∃ (t L : Int), clauseE_b1_r2 t L = true :=
  ⟨4, 47, by decide⟩

theorem ci99_E_b1_r3_inhabited : ∃ (t L : Int), clauseE_b1_r3 t L = true :=
  ⟨4, 51, by decide⟩

theorem ci99_E_b1_r4_inhabited : ∃ (t L : Int), clauseE_b1_r4 t L = true :=
  ⟨4, 55, by decide⟩

theorem ci99_E_b1_r5_inhabited : ∃ (t L : Int), clauseE_b1_r5 t L = true :=
  ⟨4, 59, by decide⟩

theorem ci99_E_b1_r6_inhabited : ∃ (t L : Int), clauseE_b1_r6 t L = true :=
  ⟨4, 63, by decide⟩

theorem ci99_E_b1_r7_inhabited : ∃ (t L : Int), clauseE_b1_r7 t L = true :=
  ⟨4, 67, by decide⟩

theorem ci99_E_b1_r8_inhabited : ∃ (t L : Int), clauseE_b1_r8 t L = true :=
  ⟨4, 71, by decide⟩

theorem ci99_E_b1_r9_inhabited : ∃ (t L : Int), clauseE_b1_r9 t L = true :=
  ⟨4, 75, by decide⟩

theorem ci99_E_b2_A_inhabited : ∃ (t L : Int), clauseE_b2_A t L = true :=
  ⟨4, 79, by decide⟩

theorem ci99_E_b2_r1_inhabited : ∃ (t L : Int), clauseE_b2_r1 t L = true :=
  ⟨4, 83, by decide⟩

theorem ci99_E_b2_r2_inhabited : ∃ (t L : Int), clauseE_b2_r2 t L = true :=
  ⟨4, 85, by decide⟩

theorem ci99_E_b2_r3_inhabited : ∃ (t L : Int), clauseE_b2_r3 t L = true :=
  ⟨4, 89, by decide⟩

theorem ci99_E_b2_r4_inhabited : ∃ (t L : Int), clauseE_b2_r4 t L = true :=
  ⟨4, 93, by decide⟩

theorem ci99_E_b2_r5_inhabited : ∃ (t L : Int), clauseE_b2_r5 t L = true :=
  ⟨4, 97, by decide⟩

theorem ci99_E_b2_r6_inhabited : ∃ (t L : Int), clauseE_b2_r6 t L = true :=
  ⟨4, 101, by decide⟩

theorem ci99_E_b2_r7_inhabited : ∃ (t L : Int), clauseE_b2_r7 t L = true :=
  ⟨4, 105, by decide⟩

theorem ci99_E_b2_r8_inhabited : ∃ (t L : Int), clauseE_b2_r8 t L = true :=
  ⟨4, 109, by decide⟩

theorem ci99_E_b2_r9_inhabited : ∃ (t L : Int), clauseE_b2_r9 t L = true :=
  ⟨4, 113, by decide⟩

theorem ci99_E_b3_Am2_inhabited : ∃ (t L : Int), clauseE_b3_Am2 t L = true :=
  ⟨4, 117, by decide⟩

theorem ci99_E_b3_B_inhabited : ∃ (t L : Int), clauseE_b3_B t L = true :=
  ⟨4, 121, by decide⟩

theorem ci99_N_b1_A_inhabited : ∃ (t L : Int), clauseN_b1_A t L = true :=
  ⟨4, 40, by decide⟩

theorem ci99_N_b1_eq_inhabited : ∃ (t L : Int), clauseN_b1_eq t L = true :=
  ⟨4, 42, by decide⟩

theorem ci99_N_b1_r1_inhabited : ∃ (t L : Int), clauseN_b1_r1 t L = true :=
  ⟨4, 44, by decide⟩

theorem ci99_N_b1_r2_inhabited : ∃ (t L : Int), clauseN_b1_r2 t L = true :=
  ⟨4, 46, by decide⟩

theorem ci99_N_b1_r3_inhabited : ∃ (t L : Int), clauseN_b1_r3 t L = true :=
  ⟨4, 50, by decide⟩

theorem ci99_N_b1_r4_inhabited : ∃ (t L : Int), clauseN_b1_r4 t L = true :=
  ⟨4, 54, by decide⟩

theorem ci99_N_b1_r5_inhabited : ∃ (t L : Int), clauseN_b1_r5 t L = true :=
  ⟨4, 58, by decide⟩

theorem ci99_N_b1_r6_inhabited : ∃ (t L : Int), clauseN_b1_r6 t L = true :=
  ⟨4, 62, by decide⟩

theorem ci99_N_b1_r7_inhabited : ∃ (t L : Int), clauseN_b1_r7 t L = true :=
  ⟨4, 66, by decide⟩

theorem ci99_N_b1_r8_inhabited : ∃ (t L : Int), clauseN_b1_r8 t L = true :=
  ⟨4, 70, by decide⟩

theorem ci99_N_b1_r9_inhabited : ∃ (t L : Int), clauseN_b1_r9 t L = true :=
  ⟨4, 74, by decide⟩

theorem ci99_N_b2_A_inhabited : ∃ (t L : Int), clauseN_b2_A t L = true :=
  ⟨4, 78, by decide⟩

theorem ci99_N_b2_r1_inhabited : ∃ (t L : Int), clauseN_b2_r1 t L = true :=
  ⟨4, 82, by decide⟩

theorem ci99_N_b2_r2_inhabited : ∃ (t L : Int), clauseN_b2_r2 t L = true :=
  ⟨4, 86, by decide⟩

theorem ci99_N_b2_r3_inhabited : ∃ (t L : Int), clauseN_b2_r3 t L = true :=
  ⟨4, 90, by decide⟩

theorem ci99_N_b2_r4_inhabited : ∃ (t L : Int), clauseN_b2_r4 t L = true :=
  ⟨4, 94, by decide⟩

theorem ci99_N_b2_r5_inhabited : ∃ (t L : Int), clauseN_b2_r5 t L = true :=
  ⟨4, 98, by decide⟩

theorem ci99_N_b2_r6_inhabited : ∃ (t L : Int), clauseN_b2_r6 t L = true :=
  ⟨4, 102, by decide⟩

theorem ci99_N_b2_r7_inhabited : ∃ (t L : Int), clauseN_b2_r7 t L = true :=
  ⟨4, 106, by decide⟩

theorem ci99_N_b2_r8_inhabited : ∃ (t L : Int), clauseN_b2_r8 t L = true :=
  ⟨4, 110, by decide⟩

theorem ci99_N_b2_r9_inhabited : ∃ (t L : Int), clauseN_b2_r9 t L = true :=
  ⟨4, 114, by decide⟩

theorem ci99_N_b3_A_inhabited : ∃ (t L : Int), clauseN_b3_A t L = true :=
  ⟨4, 118, by decide⟩

theorem ci99_N_b3_B_inhabited : ∃ (t L : Int), clauseN_b3_B t L = true :=
  ⟨5, 153, by decide⟩

theorem ci99_W_b0_A_inhabited : ∃ (t L : Int), clauseW_b0_A t L = true :=
  ⟨4, 1, by decide⟩

theorem ci99_W_b0_r1_inhabited : ∃ (t L : Int), clauseW_b0_r1 t L = true :=
  ⟨4, 3, by decide⟩

theorem ci99_W_b0_r2_inhabited : ∃ (t L : Int), clauseW_b0_r2 t L = true :=
  ⟨4, 7, by decide⟩

theorem ci99_W_b0_r3_inhabited : ∃ (t L : Int), clauseW_b0_r3 t L = true :=
  ⟨4, 11, by decide⟩

theorem ci99_W_b0_r4_inhabited : ∃ (t L : Int), clauseW_b0_r4 t L = true :=
  ⟨4, 15, by decide⟩

theorem ci99_W_b0_r5_inhabited : ∃ (t L : Int), clauseW_b0_r5 t L = true :=
  ⟨4, 19, by decide⟩

theorem ci99_W_b0_r6_inhabited : ∃ (t L : Int), clauseW_b0_r6 t L = true :=
  ⟨4, 23, by decide⟩

theorem ci99_W_b0_r7_inhabited : ∃ (t L : Int), clauseW_b0_r7 t L = true :=
  ⟨4, 27, by decide⟩

theorem ci99_W_b0_r8_inhabited : ∃ (t L : Int), clauseW_b0_r8 t L = true :=
  ⟨4, 31, by decide⟩

theorem ci99_W_b0_r9_inhabited : ∃ (t L : Int), clauseW_b0_r9 t L = true :=
  ⟨4, 35, by decide⟩

theorem ci99_W_b1_A_inhabited : ∃ (t L : Int), clauseW_b1_A t L = true :=
  ⟨4, 39, by decide⟩

theorem ci99_W_b1_r1_inhabited : ∃ (t L : Int), clauseW_b1_r1 t L = true :=
  ⟨4, 43, by decide⟩

theorem ci99_W_b1_r2_inhabited : ∃ (t L : Int), clauseW_b1_r2 t L = true :=
  ⟨4, 47, by decide⟩

theorem ci99_W_b1_r3_inhabited : ∃ (t L : Int), clauseW_b1_r3 t L = true :=
  ⟨4, 51, by decide⟩

theorem ci99_W_b1_r4_inhabited : ∃ (t L : Int), clauseW_b1_r4 t L = true :=
  ⟨4, 55, by decide⟩

theorem ci99_W_b1_r5_inhabited : ∃ (t L : Int), clauseW_b1_r5 t L = true :=
  ⟨4, 59, by decide⟩

theorem ci99_W_b1_r6_inhabited : ∃ (t L : Int), clauseW_b1_r6 t L = true :=
  ⟨4, 63, by decide⟩

theorem ci99_W_b1_r7_inhabited : ∃ (t L : Int), clauseW_b1_r7 t L = true :=
  ⟨4, 67, by decide⟩

theorem ci99_W_b1_r8_inhabited : ∃ (t L : Int), clauseW_b1_r8 t L = true :=
  ⟨4, 71, by decide⟩

theorem ci99_W_b1_r9_inhabited : ∃ (t L : Int), clauseW_b1_r9 t L = true :=
  ⟨4, 75, by decide⟩

theorem ci99_W_b2_inhabited : ∃ (t L : Int), clauseW_b2 t L = true :=
  ⟨5, 99, by decide⟩

theorem ci99_S_b0_A_inhabited : ∃ (t L : Int), clauseS_b0_A t L = true :=
  ⟨4, 0, by decide⟩

theorem ci99_S_b0_r1_inhabited : ∃ (t L : Int), clauseS_b0_r1 t L = true :=
  ⟨4, 4, by decide⟩

theorem ci99_S_b0_r2_inhabited : ∃ (t L : Int), clauseS_b0_r2 t L = true :=
  ⟨4, 8, by decide⟩

theorem ci99_S_b0_r3_inhabited : ∃ (t L : Int), clauseS_b0_r3 t L = true :=
  ⟨4, 12, by decide⟩

theorem ci99_S_b0_r4_inhabited : ∃ (t L : Int), clauseS_b0_r4 t L = true :=
  ⟨4, 16, by decide⟩

theorem ci99_S_b0_r5_inhabited : ∃ (t L : Int), clauseS_b0_r5 t L = true :=
  ⟨4, 20, by decide⟩

theorem ci99_S_b0_r6_inhabited : ∃ (t L : Int), clauseS_b0_r6 t L = true :=
  ⟨4, 24, by decide⟩

theorem ci99_S_b0_r7_inhabited : ∃ (t L : Int), clauseS_b0_r7 t L = true :=
  ⟨4, 28, by decide⟩

theorem ci99_S_b0_r8_inhabited : ∃ (t L : Int), clauseS_b0_r8 t L = true :=
  ⟨4, 32, by decide⟩

theorem ci99_S_b0_r9_inhabited : ∃ (t L : Int), clauseS_b0_r9 t L = true :=
  ⟨4, 36, by decide⟩

theorem ci99_S_b1_A_inhabited : ∃ (t L : Int), clauseS_b1_A t L = true :=
  ⟨4, 40, by decide⟩

theorem ci99_S_b1_r1_inhabited : ∃ (t L : Int), clauseS_b1_r1 t L = true :=
  ⟨4, 44, by decide⟩

theorem ci99_S_b1_r2_inhabited : ∃ (t L : Int), clauseS_b1_r2 t L = true :=
  ⟨4, 46, by decide⟩

theorem ci99_S_b1_r3_inhabited : ∃ (t L : Int), clauseS_b1_r3 t L = true :=
  ⟨4, 50, by decide⟩

theorem ci99_S_b1_r4_inhabited : ∃ (t L : Int), clauseS_b1_r4 t L = true :=
  ⟨4, 54, by decide⟩

theorem ci99_S_b1_r5_inhabited : ∃ (t L : Int), clauseS_b1_r5 t L = true :=
  ⟨4, 58, by decide⟩

theorem ci99_S_b1_r6_inhabited : ∃ (t L : Int), clauseS_b1_r6 t L = true :=
  ⟨4, 62, by decide⟩

theorem ci99_S_b1_r7_inhabited : ∃ (t L : Int), clauseS_b1_r7 t L = true :=
  ⟨4, 66, by decide⟩

theorem ci99_S_b1_r8_inhabited : ∃ (t L : Int), clauseS_b1_r8 t L = true :=
  ⟨4, 70, by decide⟩

theorem ci99_S_b1_r9_inhabited : ∃ (t L : Int), clauseS_b1_r9 t L = true :=
  ⟨4, 74, by decide⟩

theorem ci99_S_b2_A_inhabited : ∃ (t L : Int), clauseS_b2_A t L = true :=
  ⟨4, 78, by decide⟩

theorem ci99_S_b2_eq_inhabited : ∃ (t L : Int), clauseS_b2_eq t L = true :=
  ⟨4, 80, by decide⟩

theorem ci99_S_b2_r1_inhabited : ∃ (t L : Int), clauseS_b2_r1 t L = true :=
  ⟨4, 82, by decide⟩

/-! ## 5. t = 4 inhabitation count (86) -- kernel `decide` sum of flags -/

def ci99_t4_inhabited_flags : List Nat :=
  [(if clauseE_b1_r1 4 43 = true then 1 else 0), (if clauseE_b1_r2 4 47 = true then 1 else 0), (if clauseE_b1_r3 4 51 = true then 1 else 0), (if clauseE_b1_r4 4 55 = true then 1 else 0), (if clauseE_b1_r5 4 59 = true then 1 else 0), (if clauseE_b1_r6 4 63 = true then 1 else 0), (if clauseE_b1_r7 4 67 = true then 1 else 0), (if clauseE_b1_r8 4 71 = true then 1 else 0), (if clauseE_b1_r9 4 75 = true then 1 else 0), (if clauseE_b2_A 4 79 = true then 1 else 0), (if clauseE_b2_r1 4 83 = true then 1 else 0), (if clauseE_b2_r2 4 85 = true then 1 else 0), (if clauseE_b2_r3 4 89 = true then 1 else 0), (if clauseE_b2_r4 4 93 = true then 1 else 0), (if clauseE_b2_r5 4 97 = true then 1 else 0), (if clauseE_b2_r6 4 101 = true then 1 else 0), (if clauseE_b2_r7 4 105 = true then 1 else 0), (if clauseE_b2_r8 4 109 = true then 1 else 0), (if clauseE_b2_r9 4 113 = true then 1 else 0), (if clauseE_b3_Am2 4 117 = true then 1 else 0), (if clauseE_b3_B 4 121 = true then 1 else 0), (if clauseN_b1_A 4 40 = true then 1 else 0), (if clauseN_b1_eq 4 42 = true then 1 else 0), (if clauseN_b1_r1 4 44 = true then 1 else 0), (if clauseN_b1_r2 4 46 = true then 1 else 0), (if clauseN_b1_r3 4 50 = true then 1 else 0), (if clauseN_b1_r4 4 54 = true then 1 else 0), (if clauseN_b1_r5 4 58 = true then 1 else 0), (if clauseN_b1_r6 4 62 = true then 1 else 0), (if clauseN_b1_r7 4 66 = true then 1 else 0), (if clauseN_b1_r8 4 70 = true then 1 else 0), (if clauseN_b1_r9 4 74 = true then 1 else 0), (if clauseN_b2_A 4 78 = true then 1 else 0), (if clauseN_b2_r1 4 82 = true then 1 else 0), (if clauseN_b2_r2 4 86 = true then 1 else 0), (if clauseN_b2_r3 4 90 = true then 1 else 0), (if clauseN_b2_r4 4 94 = true then 1 else 0), (if clauseN_b2_r5 4 98 = true then 1 else 0), (if clauseN_b2_r6 4 102 = true then 1 else 0), (if clauseN_b2_r7 4 106 = true then 1 else 0), (if clauseN_b2_r8 4 110 = true then 1 else 0), (if clauseN_b2_r9 4 114 = true then 1 else 0), (if clauseN_b3_A 4 118 = true then 1 else 0), (if clauseN_b3_B 4 0 = true then 1 else 0), (if clauseW_b0_A 4 1 = true then 1 else 0), (if clauseW_b0_r1 4 3 = true then 1 else 0), (if clauseW_b0_r2 4 7 = true then 1 else 0), (if clauseW_b0_r3 4 11 = true then 1 else 0), (if clauseW_b0_r4 4 15 = true then 1 else 0), (if clauseW_b0_r5 4 19 = true then 1 else 0), (if clauseW_b0_r6 4 23 = true then 1 else 0), (if clauseW_b0_r7 4 27 = true then 1 else 0), (if clauseW_b0_r8 4 31 = true then 1 else 0), (if clauseW_b0_r9 4 35 = true then 1 else 0), (if clauseW_b1_A 4 39 = true then 1 else 0), (if clauseW_b1_r1 4 43 = true then 1 else 0), (if clauseW_b1_r2 4 47 = true then 1 else 0), (if clauseW_b1_r3 4 51 = true then 1 else 0), (if clauseW_b1_r4 4 55 = true then 1 else 0), (if clauseW_b1_r5 4 59 = true then 1 else 0), (if clauseW_b1_r6 4 63 = true then 1 else 0), (if clauseW_b1_r7 4 67 = true then 1 else 0), (if clauseW_b1_r8 4 71 = true then 1 else 0), (if clauseW_b1_r9 4 75 = true then 1 else 0), (if clauseW_b2 4 0 = true then 1 else 0), (if clauseS_b0_A 4 0 = true then 1 else 0), (if clauseS_b0_r1 4 4 = true then 1 else 0), (if clauseS_b0_r2 4 8 = true then 1 else 0), (if clauseS_b0_r3 4 12 = true then 1 else 0), (if clauseS_b0_r4 4 16 = true then 1 else 0), (if clauseS_b0_r5 4 20 = true then 1 else 0), (if clauseS_b0_r6 4 24 = true then 1 else 0), (if clauseS_b0_r7 4 28 = true then 1 else 0), (if clauseS_b0_r8 4 32 = true then 1 else 0), (if clauseS_b0_r9 4 36 = true then 1 else 0), (if clauseS_b1_A 4 40 = true then 1 else 0), (if clauseS_b1_r1 4 44 = true then 1 else 0), (if clauseS_b1_r2 4 46 = true then 1 else 0), (if clauseS_b1_r3 4 50 = true then 1 else 0), (if clauseS_b1_r4 4 54 = true then 1 else 0), (if clauseS_b1_r5 4 58 = true then 1 else 0), (if clauseS_b1_r6 4 62 = true then 1 else 0), (if clauseS_b1_r7 4 66 = true then 1 else 0), (if clauseS_b1_r8 4 70 = true then 1 else 0), (if clauseS_b1_r9 4 74 = true then 1 else 0), (if clauseS_b2_A 4 78 = true then 1 else 0), (if clauseS_b2_eq 4 80 = true then 1 else 0), (if clauseS_b2_r1 4 82 = true then 1 else 0)]

def ci99_t4_inhabited_count : Nat := ci99_t4_inhabited_flags.sum

theorem ci99_t4_inhabited_count_eq : ci99_t4_inhabited_count = 86 := by decide

/-! ## 6. t ∈ {4,5} emptiness audit: every clause has a witness, so 0 empty -/

def ci99_t45_inhabited_flags : List Nat :=
  [(if clauseE_b1_r1 5 54 = true then 1 else 0), (if clauseE_b1_r2 5 59 = true then 1 else 0), (if clauseE_b1_r3 5 64 = true then 1 else 0), (if clauseE_b1_r4 5 69 = true then 1 else 0), (if clauseE_b1_r5 5 74 = true then 1 else 0), (if clauseE_b1_r6 5 79 = true then 1 else 0), (if clauseE_b1_r7 5 84 = true then 1 else 0), (if clauseE_b1_r8 5 89 = true then 1 else 0), (if clauseE_b1_r9 5 94 = true then 1 else 0), (if clauseE_b2_A 5 99 = true then 1 else 0), (if clauseE_b2_r1 5 104 = true then 1 else 0), (if clauseE_b2_r2 5 107 = true then 1 else 0), (if clauseE_b2_r3 5 112 = true then 1 else 0), (if clauseE_b2_r4 5 117 = true then 1 else 0), (if clauseE_b2_r5 5 122 = true then 1 else 0), (if clauseE_b2_r6 5 127 = true then 1 else 0), (if clauseE_b2_r7 5 132 = true then 1 else 0), (if clauseE_b2_r8 5 137 = true then 1 else 0), (if clauseE_b2_r9 5 142 = true then 1 else 0), (if clauseE_b3_Am2 5 147 = true then 1 else 0), (if clauseE_b3_B 5 152 = true then 1 else 0), (if clauseN_b1_A 5 50 = true then 1 else 0), (if clauseN_b1_eq 5 53 = true then 1 else 0), (if clauseN_b1_r1 5 55 = true then 1 else 0), (if clauseN_b1_r2 5 58 = true then 1 else 0), (if clauseN_b1_r3 5 63 = true then 1 else 0), (if clauseN_b1_r4 5 68 = true then 1 else 0), (if clauseN_b1_r5 5 73 = true then 1 else 0), (if clauseN_b1_r6 5 78 = true then 1 else 0), (if clauseN_b1_r7 5 83 = true then 1 else 0), (if clauseN_b1_r8 5 88 = true then 1 else 0), (if clauseN_b1_r9 5 93 = true then 1 else 0), (if clauseN_b2_A 5 98 = true then 1 else 0), (if clauseN_b2_r1 5 103 = true then 1 else 0), (if clauseN_b2_r2 5 108 = true then 1 else 0), (if clauseN_b2_r3 5 113 = true then 1 else 0), (if clauseN_b2_r4 5 118 = true then 1 else 0), (if clauseN_b2_r5 5 123 = true then 1 else 0), (if clauseN_b2_r6 5 128 = true then 1 else 0), (if clauseN_b2_r7 5 133 = true then 1 else 0), (if clauseN_b2_r8 5 138 = true then 1 else 0), (if clauseN_b2_r9 5 143 = true then 1 else 0), (if clauseN_b3_A 5 148 = true then 1 else 0), (if clauseN_b3_B 5 153 = true then 1 else 0), (if clauseW_b0_A 5 1 = true then 1 else 0), (if clauseW_b0_r1 5 4 = true then 1 else 0), (if clauseW_b0_r2 5 9 = true then 1 else 0), (if clauseW_b0_r3 5 14 = true then 1 else 0), (if clauseW_b0_r4 5 19 = true then 1 else 0), (if clauseW_b0_r5 5 24 = true then 1 else 0), (if clauseW_b0_r6 5 29 = true then 1 else 0), (if clauseW_b0_r7 5 34 = true then 1 else 0), (if clauseW_b0_r8 5 39 = true then 1 else 0), (if clauseW_b0_r9 5 44 = true then 1 else 0), (if clauseW_b1_A 5 49 = true then 1 else 0), (if clauseW_b1_r1 5 54 = true then 1 else 0), (if clauseW_b1_r2 5 59 = true then 1 else 0), (if clauseW_b1_r3 5 64 = true then 1 else 0), (if clauseW_b1_r4 5 69 = true then 1 else 0), (if clauseW_b1_r5 5 74 = true then 1 else 0), (if clauseW_b1_r6 5 79 = true then 1 else 0), (if clauseW_b1_r7 5 84 = true then 1 else 0), (if clauseW_b1_r8 5 89 = true then 1 else 0), (if clauseW_b1_r9 5 94 = true then 1 else 0), (if clauseW_b2 5 99 = true then 1 else 0), (if clauseS_b0_A 5 0 = true then 1 else 0), (if clauseS_b0_r1 5 5 = true then 1 else 0), (if clauseS_b0_r2 5 10 = true then 1 else 0), (if clauseS_b0_r3 5 15 = true then 1 else 0), (if clauseS_b0_r4 5 20 = true then 1 else 0), (if clauseS_b0_r5 5 25 = true then 1 else 0), (if clauseS_b0_r6 5 30 = true then 1 else 0), (if clauseS_b0_r7 5 35 = true then 1 else 0), (if clauseS_b0_r8 5 40 = true then 1 else 0), (if clauseS_b0_r9 5 45 = true then 1 else 0), (if clauseS_b1_A 5 50 = true then 1 else 0), (if clauseS_b1_r1 5 55 = true then 1 else 0), (if clauseS_b1_r2 5 58 = true then 1 else 0), (if clauseS_b1_r3 5 63 = true then 1 else 0), (if clauseS_b1_r4 5 68 = true then 1 else 0), (if clauseS_b1_r5 5 73 = true then 1 else 0), (if clauseS_b1_r6 5 78 = true then 1 else 0), (if clauseS_b1_r7 5 83 = true then 1 else 0), (if clauseS_b1_r8 5 88 = true then 1 else 0), (if clauseS_b1_r9 5 93 = true then 1 else 0), (if clauseS_b2_A 5 98 = true then 1 else 0), (if clauseS_b2_eq 5 102 = true then 1 else 0), (if clauseS_b2_r1 5 103 = true then 1 else 0)]

def ci99_t45_inhabited_count : Nat := ci99_t45_inhabited_flags.sum
def ci99_empty_clauses : Nat := ci99_clause_count - ci99_t45_inhabited_count

theorem ci99_empty_clauses_eq : ci99_empty_clauses = 0 := by decide

-- The two clauses that are EMPTY at t = 4 (this is what forces min_t = 5).
-- They are NOT empty overall: each has the t = 5 witness proved above.
def ci99_t4_empty_tags : List String := ["N_b3_B", "W_b2"]
def ci99_t4_empty_count : Nat := 2

/-! ## 7. Emptiness of the two t = 4 clauses (kernel; explains min_t = 5) -/

theorem ci99_N_b3_B_empty_at_4 : ¬ (∃ L : Int, clauseN_b3_B 4 L = true) := by
  rintro ⟨L, h⟩
  have h' := of_decide_eq_true h
  rcases h' with ⟨hk, h1, h2, h3⟩
  clear hk
  rw [m99_4] at h2
  have ho : L - 3 * (10 * 4 - 1) = 4 := by omega
  rw [ho] at h3
  omega

theorem ci99_W_b2_empty_at_4 : ¬ (∃ L : Int, clauseW_b2 4 L = true) := by
  rintro ⟨L, h⟩
  have h' := of_decide_eq_true h
  rcases h' with ⟨hk, h1, h2, h3⟩
  clear hk h3
  rw [m99_4] at h2
  omega

/-! ## 8. Decidable predicate `ci99AllClausesHold` and the min-t assessment -/

def ci99AllClausesHold (t : Int) : Prop :=
  ∀ (c : Int → Bool), c ∈ allClauseFuns99 t → ∃ L : Int, c L = true

theorem ci99_all_hold_5 : ci99AllClausesHold 5 := by
  intro c hc
  simp only [allClauseFuns99, List.mem_cons, List.mem_nil_iff, or_false, false_or] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact ⟨54, by decide⟩
  · exact ⟨59, by decide⟩
  · exact ⟨64, by decide⟩
  · exact ⟨69, by decide⟩
  · exact ⟨74, by decide⟩
  · exact ⟨79, by decide⟩
  · exact ⟨84, by decide⟩
  · exact ⟨89, by decide⟩
  · exact ⟨94, by decide⟩
  · exact ⟨99, by decide⟩
  · exact ⟨104, by decide⟩
  · exact ⟨107, by decide⟩
  · exact ⟨112, by decide⟩
  · exact ⟨117, by decide⟩
  · exact ⟨122, by decide⟩
  · exact ⟨127, by decide⟩
  · exact ⟨132, by decide⟩
  · exact ⟨137, by decide⟩
  · exact ⟨142, by decide⟩
  · exact ⟨147, by decide⟩
  · exact ⟨152, by decide⟩
  · exact ⟨50, by decide⟩
  · exact ⟨53, by decide⟩
  · exact ⟨55, by decide⟩
  · exact ⟨58, by decide⟩
  · exact ⟨63, by decide⟩
  · exact ⟨68, by decide⟩
  · exact ⟨73, by decide⟩
  · exact ⟨78, by decide⟩
  · exact ⟨83, by decide⟩
  · exact ⟨88, by decide⟩
  · exact ⟨93, by decide⟩
  · exact ⟨98, by decide⟩
  · exact ⟨103, by decide⟩
  · exact ⟨108, by decide⟩
  · exact ⟨113, by decide⟩
  · exact ⟨118, by decide⟩
  · exact ⟨123, by decide⟩
  · exact ⟨128, by decide⟩
  · exact ⟨133, by decide⟩
  · exact ⟨138, by decide⟩
  · exact ⟨143, by decide⟩
  · exact ⟨148, by decide⟩
  · exact ⟨153, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨14, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨24, by decide⟩
  · exact ⟨29, by decide⟩
  · exact ⟨34, by decide⟩
  · exact ⟨39, by decide⟩
  · exact ⟨44, by decide⟩
  · exact ⟨49, by decide⟩
  · exact ⟨54, by decide⟩
  · exact ⟨59, by decide⟩
  · exact ⟨64, by decide⟩
  · exact ⟨69, by decide⟩
  · exact ⟨74, by decide⟩
  · exact ⟨79, by decide⟩
  · exact ⟨84, by decide⟩
  · exact ⟨89, by decide⟩
  · exact ⟨94, by decide⟩
  · exact ⟨99, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨20, by decide⟩
  · exact ⟨25, by decide⟩
  · exact ⟨30, by decide⟩
  · exact ⟨35, by decide⟩
  · exact ⟨40, by decide⟩
  · exact ⟨45, by decide⟩
  · exact ⟨50, by decide⟩
  · exact ⟨55, by decide⟩
  · exact ⟨58, by decide⟩
  · exact ⟨63, by decide⟩
  · exact ⟨68, by decide⟩
  · exact ⟨73, by decide⟩
  · exact ⟨78, by decide⟩
  · exact ⟨83, by decide⟩
  · exact ⟨88, by decide⟩
  · exact ⟨93, by decide⟩
  · exact ⟨98, by decide⟩
  · exact ⟨102, by decide⟩
  · exact ⟨103, by decide⟩

theorem ci99_not_all_hold_4 : ¬ ci99AllClausesHold 4 := by
  intro h
  have hm : clauseN_b3_B 4 ∈ allClauseFuns99 4 := by simp [allClauseFuns99]
  have he : ∃ L : Int, clauseN_b3_B 4 L = true := h (clauseN_b3_B 4) hm
  exact ci99_N_b3_B_empty_at_4 he

/-! ## 9. Axiom audit -/

#print axioms ci99_E_b1_r1_inhabited
#print axioms ci99_E_b1_r2_inhabited
#print axioms ci99_E_b1_r3_inhabited
#print axioms ci99_E_b1_r4_inhabited
#print axioms ci99_E_b1_r5_inhabited
#print axioms ci99_E_b1_r6_inhabited
#print axioms ci99_E_b1_r7_inhabited
#print axioms ci99_E_b1_r8_inhabited
#print axioms ci99_E_b1_r9_inhabited
#print axioms ci99_E_b2_A_inhabited
#print axioms ci99_E_b2_r1_inhabited
#print axioms ci99_E_b2_r2_inhabited
#print axioms ci99_E_b2_r3_inhabited
#print axioms ci99_E_b2_r4_inhabited
#print axioms ci99_E_b2_r5_inhabited
#print axioms ci99_E_b2_r6_inhabited
#print axioms ci99_E_b2_r7_inhabited
#print axioms ci99_E_b2_r8_inhabited
#print axioms ci99_E_b2_r9_inhabited
#print axioms ci99_E_b3_Am2_inhabited
#print axioms ci99_E_b3_B_inhabited
#print axioms ci99_N_b1_A_inhabited
#print axioms ci99_N_b1_eq_inhabited
#print axioms ci99_N_b1_r1_inhabited
#print axioms ci99_N_b1_r2_inhabited
#print axioms ci99_N_b1_r3_inhabited
#print axioms ci99_N_b1_r4_inhabited
#print axioms ci99_N_b1_r5_inhabited
#print axioms ci99_N_b1_r6_inhabited
#print axioms ci99_N_b1_r7_inhabited
#print axioms ci99_N_b1_r8_inhabited
#print axioms ci99_N_b1_r9_inhabited
#print axioms ci99_N_b2_A_inhabited
#print axioms ci99_N_b2_r1_inhabited
#print axioms ci99_N_b2_r2_inhabited
#print axioms ci99_N_b2_r3_inhabited
#print axioms ci99_N_b2_r4_inhabited
#print axioms ci99_N_b2_r5_inhabited
#print axioms ci99_N_b2_r6_inhabited
#print axioms ci99_N_b2_r7_inhabited
#print axioms ci99_N_b2_r8_inhabited
#print axioms ci99_N_b2_r9_inhabited
#print axioms ci99_N_b3_A_inhabited
#print axioms ci99_N_b3_B_inhabited
#print axioms ci99_W_b0_A_inhabited
#print axioms ci99_W_b0_r1_inhabited
#print axioms ci99_W_b0_r2_inhabited
#print axioms ci99_W_b0_r3_inhabited
#print axioms ci99_W_b0_r4_inhabited
#print axioms ci99_W_b0_r5_inhabited
#print axioms ci99_W_b0_r6_inhabited
#print axioms ci99_W_b0_r7_inhabited
#print axioms ci99_W_b0_r8_inhabited
#print axioms ci99_W_b0_r9_inhabited
#print axioms ci99_W_b1_A_inhabited
#print axioms ci99_W_b1_r1_inhabited
#print axioms ci99_W_b1_r2_inhabited
#print axioms ci99_W_b1_r3_inhabited
#print axioms ci99_W_b1_r4_inhabited
#print axioms ci99_W_b1_r5_inhabited
#print axioms ci99_W_b1_r6_inhabited
#print axioms ci99_W_b1_r7_inhabited
#print axioms ci99_W_b1_r8_inhabited
#print axioms ci99_W_b1_r9_inhabited
#print axioms ci99_W_b2_inhabited
#print axioms ci99_S_b0_A_inhabited
#print axioms ci99_S_b0_r1_inhabited
#print axioms ci99_S_b0_r2_inhabited
#print axioms ci99_S_b0_r3_inhabited
#print axioms ci99_S_b0_r4_inhabited
#print axioms ci99_S_b0_r5_inhabited
#print axioms ci99_S_b0_r6_inhabited
#print axioms ci99_S_b0_r7_inhabited
#print axioms ci99_S_b0_r8_inhabited
#print axioms ci99_S_b0_r9_inhabited
#print axioms ci99_S_b1_A_inhabited
#print axioms ci99_S_b1_r1_inhabited
#print axioms ci99_S_b1_r2_inhabited
#print axioms ci99_S_b1_r3_inhabited
#print axioms ci99_S_b1_r4_inhabited
#print axioms ci99_S_b1_r5_inhabited
#print axioms ci99_S_b1_r6_inhabited
#print axioms ci99_S_b1_r7_inhabited
#print axioms ci99_S_b1_r8_inhabited
#print axioms ci99_S_b1_r9_inhabited
#print axioms ci99_S_b2_A_inhabited
#print axioms ci99_S_b2_eq_inhabited
#print axioms ci99_S_b2_r1_inhabited
#print axioms ci99_clause_count_eq
#print axioms ci99_t4_inhabited_count_eq
#print axioms ci99_empty_clauses_eq
#print axioms ci99_N_b3_B_empty_at_4
#print axioms ci99_W_b2_empty_at_4
#print axioms ci99_all_hold_5
#print axioms ci99_not_all_hold_4
#print axioms a99_spec
#print axioms b99_spec
#print axioms cap99_spec
#print axioms m99_4

end CaseI99
end LangtonsAnt

