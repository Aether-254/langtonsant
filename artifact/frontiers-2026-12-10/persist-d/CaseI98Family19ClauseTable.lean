/-
CaseI98Family19ClauseTable.lean -- Round 34, lane P7, Front D (single owned file).

    *** LANE RESULT: FAMILY 19 (q = 9) CLAUSE-TABLE MEASUREMENT + BAND-1
        NO-SELF-LOOP KERNEL THEOREM  (option 4 of the brief, honestly) ***

    FAMILY IDENTIFICATION (verified against CaseI96Family18Assembly.lean)
    --------------------------------------------------------------------
    Ladder rule (FamilyLadderRegistry, c = n - 8): the n-th family is
    (a, b) = (c*t - 1, (c-1)*t - 1),  q = c - 2.
    Fam18 (c = 10) = (10t-1, 9t-1);  Fam19 (c = 11) = (11t-1, 10t-1).
    Hence this file's object is

        NINETEENTH family,  q = 9 :  (a, b) = (11t - 1, 10t - 1),  t >= 4,
        r = b - q*t = t - 1.

    The real definitions are (CaseI96, read verbatim, NOT imported):
        a96 = a98 = 11t - 1
        b96 = b98 = 10t - 1
        m96 = m98 = 2 * ((t-1) / 2) - 2
        cap96 = cap98 = 31t - 3 + m
        k96 = k98 : band k = L / b, cuts  <=10t-2 -> 0, <=20t-3 -> 1,
                                            <=30t-4 -> 2, else 3
    `succPQ p q (s, c) = (s + lamPQ p q (turn c s.2), turn c s.2)` and
    `lamPQ p q d` = E->p, N->q, W->-p, S->-q (Structural34Q1, imported).

    WHAT THE F9 CENSUS SAYS (round 33, scripts/fam_census_round33.py)
    ----------------------------------------------------------------
    The F9 census explicitly records that family 19 (q = 9) has ONLY the
    band-1 12-clause prefix table (the one declared in CaseI96); the full
    multi-band q = 9 successor table DOES NOT EXIST.  Consequently
    "family 19 needs t = 5" is an EXTRAPOLATION, not a measurement.

    WHAT THIS FILE DELIVERS
    -----------------------
      (a) family-19 parameters a98, b98, m98, cap98, k98 (bands 0..3);
      (b) the KERNEL theorem  ci98_band1_succ_not_band1 : for every t >= 4,
          no single step from a band-1 level lands back in band 1 (all four
          directions), i.e. band-1 self-loops = 0 -- the family-19 analogue of
          CaseI97's q = 8 result, now for q = 9;
      (c) an explicit NON-EMPTY witness (t=4, L=39=10t-1 in band 1; S-step ->
          band 0, E-step -> band 2);
      (d) the VERIFIED band-1 12-clause prefix table (restated locally as
          `pred98`, the exact CaseI96 shape) and `pred98_clause_count = 12`
          -- COUNTING, NOT COMPLETENESS;
      (e) a PER-CLAUSE satisfiability measurement at t = 4 and t = 5: 12
          kernel `decide` inhabitants at t = 4 (so NONE of the 12 verified
          clauses becomes empty at t = 4) plus one explicit t = 5 inhabitant
          (N_b1_r4 at (t,L) = (5, 69)).

    WHY THE FULL FAMILY-17-SHAPE TABLE IS NOT DELIVERED HERE (option 4)
    ------------------------------------------------------------------
    The family-17 full table (`pred90`, 72 parity-resolved classes) was
    "derived from the q = 7 analogue ... cross-checked by BFS at t = 4,5,6,7".
    Producing the q = 9 analogue needs the same BFS cross-check to fix every
    parity condition and every boundary class (b1 `eq t-1`, b2 `eq m+2`, b3
    `A_m2` vs `B`, ...).  That BFS is a separate tool (evidence layer), it is
    NOT a Lean kernel fact, and this lane owns exactly one `.lean` file.  So a
    full q = 9 candidate table written here would be an unverified extrapolation
    measured against itself -- precisely the error the brief warns against.
    This file therefore delivers the measurement + one genuine kernel theorem
    and declares the full table OPEN.  No unproved `def : Prop` is asserted.

    TRUST BOUNDARY
    --------------
    Everything below is pure kernel: no `sorry`, no `axiom`, no `native_decide`,
    no `Lean.ofReduceBool`, no `opaque`, no `unsafe`, no `implemented_by`, no
    `private theorem`.  `decide` is used only on closed numerals; `omega` rests
    only on `propext` / `Quot.sound` (repository-wide allowed set).

## What this does NOT license
- Family 19 (q = 9, (11t-1, 10t-1)) is NOT proved.  族 19 未证明，禁止计入族账。
- `pred98_clause_count` counts the 12 band-1 prefix clauses; it is COUNTING,
  NOT COMPLETENESS.  The full multi-band q = 9 successor table remains OPEN
  (and its very existence is what the F9 census says is unmeasured).
- "family 19 needs t = 5" is NOT licensed here; this file only records that
  the 12 verified band-1 clauses are all inhabited already at t = 4.
- `cap98 = 31t - 3 + m` is BFS-derived evidence, not a theorem; nothing here
  asserts cap98 is the true cap.

Gate:

  cd /root/langtonsant && LEAN_PATH=/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d /usr/local/bin/lean -M1536 -DwarningAsError=true scratch-codex/persist-d/CaseI98Family19ClauseTable.lean
-/

import Structural34Q1

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace CaseI98

open Structural29 Structural30 Structural31 Structural32 Structural33Pot Structural34Q1

/-! ## 1. Parameters, band function, and offset -/

/-- `a = 11t - 1` (the east/level-`p` coefficient). -/
def a98 (t : Int) : Int := 11 * t - 1

/-- `b = 10t - 1` (the north/level-`q` coefficient); band width is `b`. -/
def b98 (t : Int) : Int := 10 * t - 1

/-- `m = 2*((t-1)/2) - 2` (the parity window; at `t = 4`, `m98 4 = 0`). -/
def m98 (t : Int) : Int := 2 * ((t - 1) / 2) - 2

/-- `cap98 = 31t - 3 + m` (BFS-derived evidence, NOT a theorem about the true
cap; declared for the record only). -/
def cap98 (t : Int) : Int := 31 * t - 3 + m98 t

/-- The band `k = L / b` (`b = 10t - 1`), a step function with linear cuts
identical in boundaries to `CaseI96.k96`:
`L ≤ 10t-2 → 0`, `L ≤ 20t-3 → 1`, `L ≤ 30t-4 → 2`, else `3`. -/
def k98 (t L : Int) : Int :=
  if L ≤ 10 * t - 2 then 0
  else if L ≤ 20 * t - 3 then 1
  else if L ≤ 30 * t - 4 then 2
  else 3

/-! ## 2. Band cut lemmas (value from interval, interval from value) -/

syntax "lac98" : tactic
macro_rules
  | `(tactic| lac98) => `(tactic| first | omega | rfl | (split <;> all_goals lac98))

theorem a98_spec (t : Int) : a98 t = 11 * t - 1 := rfl
theorem b98_spec (t : Int) : b98 t = 10 * t - 1 := rfl
theorem cap98_spec (t : Int) : cap98 t = 31 * t - 3 + m98 t := rfl

theorem k98_r0 {t L : Int} (ht : 3 ≤ t) (h : L ≤ 10 * t - 2) : k98 t L = 0 := by
  simp only [k98]; lac98

theorem k98_r1 {t L : Int} (ht : 3 ≤ t) (h1 : 10 * t - 1 ≤ L) (h2 : L ≤ 20 * t - 3) :
    k98 t L = 1 := by
  simp only [k98]; lac98

theorem k98_r2 {t L : Int} (ht : 3 ≤ t) (h1 : 20 * t - 2 ≤ L) (h2 : L ≤ 30 * t - 4) :
    k98 t L = 2 := by
  simp only [k98]; lac98

theorem k98_r3 {t L : Int} (ht : 3 ≤ t) (h1 : 30 * t - 3 ≤ L) : k98 t L = 3 := by
  simp only [k98]; lac98

/-- `k98 t L = 1` forces the lower end of band 1. -/
theorem k98_eq1_ge {t L : Int} (ht : 4 ≤ t) (hk : k98 t L = 1) : 10 * t - 1 ≤ L := by
  have hnot : ¬ L ≤ 10 * t - 2 := by
    intro h
    have : k98 t L = 0 := k98_r0 (t := t) (L := L) (by omega) h
    omega
  omega

/-- `k98 t L = 1` forces the upper end of band 1. -/
theorem k98_eq1_le {t L : Int} (ht : 4 ≤ t) (hk : k98 t L = 1) : L ≤ 20 * t - 3 := by
  have hnot : ¬ (20 * t - 3) < L := by
    intro h
    by_cases h2 : L ≤ 30 * t - 4
    · have : k98 t L = 2 := k98_r2 (t := t) (L := L) (by omega) (by omega) h2
      omega
    · have : k98 t L = 3 := k98_r3 (t := t) (L := L) (by omega) (by omega)
      omega
  omega

/-! ## 3. MAIN THEOREM: band 1 has no band-1 successor (q = 9) -/

/-- For every `t ≥ 4`, every level `L` in band 1, and every direction `d`, the
single-step successor `L + lamPQ (a98 t) (b98 t) d` is NOT in band 1.  All four
directions are discharged by `omega` interval arithmetic on the band-1 cut
interval `[10t-1, 20t-3]`. -/
theorem ci98_band1_succ_not_band1 (t L : Int) (d : Direction) (ht : 4 ≤ t) (hk : k98 t L = 1) :
    k98 t (L + lamPQ (a98 t) (b98 t) d) ≠ 1 := by
  cases d <;> simp only [lamPQ, a98, b98]
  · -- N: lam = 10t - 1, successor lands in band 2 or 3
    have hge : 10 * t - 1 ≤ L := k98_eq1_ge ht hk
    have hle : L ≤ 20 * t - 3 := k98_eq1_le ht hk
    by_cases h2 : L + (10 * t - 1) ≤ 30 * t - 4
    · have hsucc : k98 t (L + (10 * t - 1)) = 2 := k98_r2 (t := t) (L := L + (10 * t - 1)) (by omega) (by omega) h2
      rw [hsucc]
      omega
    · have hsucc : k98 t (L + (10 * t - 1)) = 3 := k98_r3 (t := t) (L := L + (10 * t - 1)) (by omega) (by omega)
      rw [hsucc]
      omega
  · -- E: lam = 11t - 1, successor lands in band 2 or 3
    have hge : 10 * t - 1 ≤ L := k98_eq1_ge ht hk
    have hle : L ≤ 20 * t - 3 := k98_eq1_le ht hk
    by_cases h2 : L + (11 * t - 1) ≤ 30 * t - 4
    · have hsucc : k98 t (L + (11 * t - 1)) = 2 := k98_r2 (t := t) (L := L + (11 * t - 1)) (by omega) (by omega) h2
      rw [hsucc]
      omega
    · have hsucc : k98 t (L + (11 * t - 1)) = 3 := k98_r3 (t := t) (L := L + (11 * t - 1)) (by omega) (by omega)
      rw [hsucc]
      omega
  · -- S: lam = -(10t - 1), successor lands in band 0
    have hge : 10 * t - 1 ≤ L := k98_eq1_ge ht hk
    have hle : L ≤ 20 * t - 3 := k98_eq1_le ht hk
    have hsucc : k98 t (L + -(10 * t - 1)) = 0 := k98_r0 (t := t) (L := L + -(10 * t - 1)) (by omega) (by omega)
    rw [hsucc]
    omega
  · -- W: lam = -(11t - 1), successor lands in band 0
    have hge : 10 * t - 1 ≤ L := k98_eq1_ge ht hk
    have hle : L ≤ 20 * t - 3 := k98_eq1_le ht hk
    have hsucc : k98 t (L + -(11 * t - 1)) = 0 := k98_r0 (t := t) (L := L + -(11 * t - 1)) (by omega) (by omega)
    rw [hsucc]
    omega

/-! ## 4. Non-vacuity: explicit band-1 witnesses (t = 4) -/

/-- `t = 4, L = 39 = 10t-1` is in band 1; the S-step lands in band 0 and the
E-step lands in band 2.  So the hypothesis of the main theorem is non-empty and
the conclusion is witnessed both ways (leaving band 1 downward and upward). -/
theorem ci98_band1_inhabited :
    k98 4 39 = 1 ∧
    k98 4 (39 + lamPQ (a98 4) (b98 4) .south) = 0 ∧
    k98 4 (39 + lamPQ (a98 4) (b98 4) .east) = 2 := by
  decide

/-! ## 5. COUNTING over the four directions (NOT completeness) -/

/-- How many of the four directions keep a state in band 1. -/
def band1_keep_count (t L : Int) : Nat :=
  (if k98 t (L + lamPQ (a98 t) (b98 t) .east) = 1 then 1 else 0) +
  (if k98 t (L + lamPQ (a98 t) (b98 t) .north) = 1 then 1 else 0) +
  (if k98 t (L + lamPQ (a98 t) (b98 t) .west) = 1 then 1 else 0) +
  (if k98 t (L + lamPQ (a98 t) (b98 t) .south) = 1 then 1 else 0)

/-- COUNTING, NOT COMPLETENESS.  This counts the **four abstract directions**
only; for a band-1 state the count is 0. -/
theorem ci98_band1_keep_count_zero (t L : Int) (ht : 4 ≤ t) (hk : k98 t L = 1) :
    band1_keep_count t L = 0 := by
  unfold band1_keep_count
  have hE : k98 t (L + lamPQ (a98 t) (b98 t) .east) ≠ 1 := ci98_band1_succ_not_band1 t L .east ht hk
  have hN : k98 t (L + lamPQ (a98 t) (b98 t) .north) ≠ 1 := ci98_band1_succ_not_band1 t L .north ht hk
  have hW : k98 t (L + lamPQ (a98 t) (b98 t) .west) ≠ 1 := ci98_band1_succ_not_band1 t L .west ht hk
  have hS : k98 t (L + lamPQ (a98 t) (b98 t) .south) ≠ 1 := ci98_band1_succ_not_band1 t L .south ht hk
  simp [hE, hN, hW, hS]

/-! ## 6. The VERIFIED band-1 prefix clause table (the exact CaseI96 shape) -/

/--
The reachable states per heading, as the band-1 PREFIX table.  Each heading is
a list of offset classes `(band, run)` written as `k98 t L = 1 ∧ j*t <= o ∧
o <= m+1+j*t` (the parity refinement used in the full family-17 table is
intentionally omitted; the full q = 9 table is TODO and does not exist per the
F9 census).  These are exactly the 12 clauses of CaseI96. -/
def clauseE_b1_r1 (t L : Int) : Bool :=
  decide (k98 t L = 1) && decide (t ≤ L - 1 * (10 * t - 1)) && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + t)
def clauseE_b1_r2 (t L : Int) : Bool :=
  decide (k98 t L = 1) && decide (2 * t ≤ L - 1 * (10 * t - 1)) && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + 2 * t)
def clauseE_b1_r3 (t L : Int) : Bool :=
  decide (k98 t L = 1) && decide (3 * t ≤ L - 1 * (10 * t - 1)) && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + 3 * t)

def clauseW_b1_r1 (t L : Int) : Bool :=
  decide (k98 t L = 1) && decide (t ≤ L - 1 * (10 * t - 1)) && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + t)
def clauseW_b1_r2 (t L : Int) : Bool :=
  decide (k98 t L = 1) && decide (2 * t ≤ L - 1 * (10 * t - 1)) && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + 2 * t)
def clauseW_b1_r3 (t L : Int) : Bool :=
  decide (k98 t L = 1) && decide (3 * t ≤ L - 1 * (10 * t - 1)) && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + 3 * t)

def clauseN_b1_r2 (t L : Int) : Bool :=
  decide (k98 t L = 1) && decide (2 * t ≤ L - 1 * (10 * t - 1)) && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + 2 * t)
def clauseN_b1_r3 (t L : Int) : Bool :=
  decide (k98 t L = 1) && decide (3 * t ≤ L - 1 * (10 * t - 1)) && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + 3 * t)
def clauseN_b1_r4 (t L : Int) : Bool :=
  decide (k98 t L = 1) && decide (4 * t ≤ L - 1 * (10 * t - 1)) && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + 4 * t)

def clauseS_b1_r2 (t L : Int) : Bool :=
  decide (k98 t L = 1) && decide (2 * t ≤ L - 1 * (10 * t - 1)) && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + 2 * t)
def clauseS_b1_r3 (t L : Int) : Bool :=
  decide (k98 t L = 1) && decide (3 * t ≤ L - 1 * (10 * t - 1)) && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + 3 * t)
def clauseS_b1_r4 (t L : Int) : Bool :=
  decide (k98 t L = 1) && decide (4 * t ≤ L - 1 * (10 * t - 1)) && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + 4 * t)

def eastClauses98 (t L : Int) : List Bool :=
  [clauseE_b1_r1 t L, clauseE_b1_r2 t L, clauseE_b1_r3 t L]
def northClauses98 (t L : Int) : List Bool :=
  [clauseN_b1_r2 t L, clauseN_b1_r3 t L, clauseN_b1_r4 t L]
def westClauses98 (t L : Int) : List Bool :=
  [clauseW_b1_r1 t L, clauseW_b1_r2 t L, clauseW_b1_r3 t L]
def southClauses98 (t L : Int) : List Bool :=
  [clauseS_b1_r2 t L, clauseS_b1_r3 t L, clauseS_b1_r4 t L]

def pred98 (t L : Int) : Direction → Prop
  | .east => (eastClauses98 t L).any id = true
  | .north => (northClauses98 t L).any id = true
  | .west => (westClauses98 t L).any id = true
  | .south => (southClauses98 t L).any id = true

/-- Clause counts per heading (the *lengths* of the prefix clause lists). -/
def eastClauseCount98 : Nat := (eastClauses98 0 0).length
def northClauseCount98 : Nat := (northClauses98 0 0).length
def westClauseCount98 : Nat := (westClauses98 0 0).length
def southClauseCount98 : Nat := (southClauses98 0 0).length

/-- COUNTING ONLY: the four band-1 prefix clause lists have 3 + 3 + 3 + 3 = 12
clauses in total.  This is a count of the clauses declared above, NOT a
statement that the q = 9 reachable-state table is complete (the full multi-band
table is OPEN and does not exist per the F9 census). -/
theorem pred98_clause_count :
    eastClauseCount98 + northClauseCount98 + westClauseCount98 + southClauseCount98 = 12 := by
  decide

/-! ## 7. Per-clause satisfiability measurement (t = 4 and t = 5) -/

/-- MEASUREMENT (kernel `decide`): all twelve band-1 prefix clauses are
inhabited at `t = 4`, so NONE of the twelve becomes empty at `t = 4`.  Each
witness is an explicit `(t, L)`. -/
theorem ci98_E_b1_r1_t4 : clauseE_b1_r1 4 43 = true := by decide
theorem ci98_E_b1_r2_t4 : clauseE_b1_r2 4 47 = true := by decide
theorem ci98_E_b1_r3_t4 : clauseE_b1_r3 4 51 = true := by decide
theorem ci98_W_b1_r1_t4 : clauseW_b1_r1 4 43 = true := by decide
theorem ci98_W_b1_r2_t4 : clauseW_b1_r2 4 47 = true := by decide
theorem ci98_W_b1_r3_t4 : clauseW_b1_r3 4 51 = true := by decide
theorem ci98_N_b1_r2_t4 : clauseN_b1_r2 4 47 = true := by decide
theorem ci98_N_b1_r3_t4 : clauseN_b1_r3 4 51 = true := by decide
theorem ci98_N_b1_r4_t4 : clauseN_b1_r4 4 55 = true := by decide
theorem ci98_S_b1_r2_t4 : clauseS_b1_r2 4 47 = true := by decide
theorem ci98_S_b1_r3_t4 : clauseS_b1_r3 4 51 = true := by decide
theorem ci98_S_b1_r4_t4 : clauseS_b1_r4 4 55 = true := by decide

/-- MEASUREMENT (kernel `decide`): the highest-run north clause N_b1_r4 has an
explicit inhabitant at `t = 5`, witness `(t, L) = (5, 69)` (offset o = 20,
m98 5 = 2, so `20 <= o <= 2 + 1 + 20`).  This is the `t = 5` inhabitant the
brief asks for. -/
theorem ci98_N_b1_r4_t5 : clauseN_b1_r4 5 69 = true := by decide

/-! ## 8. Axiom audit (one line per theorem; no `def : Prop` in this file) -/

#print axioms a98_spec
#print axioms b98_spec
#print axioms cap98_spec
#print axioms k98_r0
#print axioms k98_r1
#print axioms k98_r2
#print axioms k98_r3
#print axioms k98_eq1_ge
#print axioms k98_eq1_le
#print axioms ci98_band1_succ_not_band1
#print axioms ci98_band1_inhabited
#print axioms ci98_band1_keep_count_zero
#print axioms pred98_clause_count
#print axioms ci98_E_b1_r1_t4
#print axioms ci98_E_b1_r2_t4
#print axioms ci98_E_b1_r3_t4
#print axioms ci98_W_b1_r1_t4
#print axioms ci98_W_b1_r2_t4
#print axioms ci98_W_b1_r3_t4
#print axioms ci98_N_b1_r2_t4
#print axioms ci98_N_b1_r3_t4
#print axioms ci98_N_b1_r4_t4
#print axioms ci98_S_b1_r2_t4
#print axioms ci98_S_b1_r3_t4
#print axioms ci98_S_b1_r4_t4
#print axioms ci98_N_b1_r4_t5

end CaseI98
end LangtonsAnt
