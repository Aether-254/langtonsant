/-
CaseI85SixteenthFamilyExtend.lean -- EXTENSION module (research track D).

FAMILY.  The SIXTEENTH Case I family (q = 6, r = t - 1):

    (a, b) = (8t - 1, 7t - 1),  t >= 4,   q = b div t = 6,  r = t - 1,

i.e. the ladder rule (a,b) = (c*t-1, (c-1)*t-1) with c = 8  ->  n = 16.
This is the q = 6 family whose excess law (BFS-verified for t = 4..14) is
E(t) = 2*floor((t-1)/2) - 1, i.e.  a + 2b + E(t) = 22t - 4 + 2*((t-1)/2) <= H.

RELATION TO CaseI84SixteenthFamilyPrefix.  The prefix module (P6, already
gated) provides a84, b84, m84, cap84, k84, o84, X84, c84, phi84 and 12 short
phi-advance run-reductions `case84_*`.  THIS module imports that prefix and
adds the missing pieces needed to push the closure further.

WHAT THIS MODULE PROVES
-----------------------
  (a) The missing potential-reduction lemmas for the "edge" runs that the
      prefix did not need: X85_r0hi / c85_r0hi, X85_r1lo / c85_r1lo,
      X85_r6 / c85_r6, X85_le / c85_le, X85_mid / c85_mid.
  (b) `case85_<D>_b<k>_<run>`: a batch of INDEPENDENT, SHORT single-step
      phi-advance lemmas (each `cases c` + `omega` only) closing the classes
      the prefix left open.  Each states:

        phi84 t (succPQ (a84 t) (b84 t) (L, d) c).1
            = addPoint (phi84 t L) (u34 (turn c d))

      under the class bounds of the source state and the legality window
      [0, cap84 t] of the successor.  (This is the POTENTIAL-ADVANCE half of
      closure; it deliberately does NOT re-derive the reachability-predicate
      membership, which is declared OPEN below.)

WHAT IS STILL OPEN
------------------
  * The universal single-step membership closure `caseI84_step_open` (in the
    prefix) remains unproved: proving  pred84 (succ)  for every class would
    need a giant `rcases`/`cases` wall, which repeatedly exceeds the kernel
    memory budget (the same failure that killed CaseI80/CaseI83).
  * `no_drift_of_depth_cap84` and the sharp excess bound
    `22t - 4 + 2*((t-1)/2) <= H` consequently remain OPEN.  They are stated
    honestly as Prop below, NOT proved, NOT faked.

Trust base: pure kernel only.  No `sorry`, no `axiom`, no `native_decide`,
no `Lean.ofReduceBool`, no `opaque`, no `unsafe`, no `implemented_by`.

Gate:
  cd /root/langtonsant/scratch-codex/persist-d
  export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
  /usr/local/bin/lean -M1536 -DwarningAsError=true CaseI85SixteenthFamilyExtend.lean
-/

import CaseI84SixteenthFamilyPrefix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace CaseI85

open LangtonsAnt.CaseI84
open Structural29 Structural30 Structural31 Structural32 Structural33Pot Structural34Q1

/-! ## 1. Missing potential-reduction lemmas (edge runs of the q = 6 staircase) -/

/-- Run edge `A_m2`/`eq`: `o <= m + 2` with `k >= 2` still belongs to the low
lane `7o - 7m - 1` (the `k <= 1` middle branch is not taken). -/
theorem X85_r0hi {t k o : Int} (ht : 4 ≤ t) (hk : 2 ≤ k) (h : o ≤ m84 t + 2) :
    X84 t k o = 7 * o - 7 * m84 t - 1 := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  by_cases ho : o ≤ m84 t + 1
  · simp [X84, ho]
  · have ho2 : o = m84 t + 2 := by omega
    have hle : o ≤ t - 1 := by omega
    have hk' : ¬ k ≤ 1 := by omega
    simp [X84, ho, hle, hk']

theorem c85_r0hi {t k o : Int} (ht : 4 ≤ t) (hk : 2 ≤ k) (h : o ≤ m84 t + 2) :
    c84 t k o = -(8) * o + 8 * m84 t - 2 := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  by_cases ho : o ≤ m84 t + 1
  · simp [c84, ho]
  · have ho2 : o = m84 t + 2 := by omega
    have hle : o ≤ t - 1 := by omega
    have hk' : ¬ k ≤ 1 := by omega
    simp [c84, ho, hle, hk']

/-- Low-lane edge `A_mm1` helper (unused directly but recorded): `o <= m+1`
for the base value. -/
theorem X85_le {t k o : Int} (ht : 4 ≤ t) (h : o ≤ m84 t + 1) :
    X84 t k o = 7 * o - 7 * m84 t - 1 := by
  simp [X84, h]

theorem c85_le {t k o : Int} (ht : 4 ≤ t) (h : o ≤ m84 t + 1) :
    c84 t k o = -(8) * o + 8 * m84 t - 2 := by
  simp [c84, h]

/-- Middle-lane edge (`m + 2 <= o <= t - 1`, `k >= 2`): also the base value. -/
theorem X85_mid {t k o : Int} (ht : 4 ≤ t) (h1 : m84 t + 2 ≤ o) (h2 : o ≤ t - 1) (hk : 2 ≤ k) :
    X84 t k o = 7 * o - 7 * m84 t - 1 := by
  have hneg : ¬ o ≤ m84 t + 1 := by omega
  have hk' : ¬ k ≤ 1 := by omega
  simp [X84, hneg, h2, hk']

theorem c85_mid {t k o : Int} (ht : 4 ≤ t) (h1 : m84 t + 2 ≤ o) (h2 : o ≤ t - 1) (hk : 2 ≤ k) :
    c84 t k o = -(8) * o + 8 * m84 t - 2 := by
  have hneg : ¬ o ≤ m84 t + 1 := by omega
  have hk' : ¬ k ≤ 1 := by omega
  simp [c84, hneg, h2, hk']

/-- Run 1 low entry (band 0/1, `k <= 1`): `t - 1 <= o <= m + 1 + t` gives the
`- b` step (the `k <= 1` middle branch is the same value as run 1). -/
theorem X85_r1lo {t k o : Int} (ht : 4 ≤ t) (hk : k ≤ 1) (h1 : t - 1 ≤ o) (h2 : o ≤ m84 t + 1 + t) :
    X84 t k o = 7 * o - 7 * m84 t - 1 - b84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hneg : ¬ o ≤ m84 t + 1 := by omega
  by_cases ho : o ≤ t - 1
  · simp [X84, hneg, ho, hk]
  · have hneg2 : ¬ o ≤ t - 1 := by omega
    simp [X84, hneg, hneg2, h2]

theorem c85_r1lo {t k o : Int} (ht : 4 ≤ t) (hk : k ≤ 1) (h1 : t - 1 ≤ o) (h2 : o ≤ m84 t + 1 + t) :
    c84 t k o = -(8) * o + 8 * m84 t - 2 + a84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hneg : ¬ o ≤ m84 t + 1 := by omega
  by_cases ho : o ≤ t - 1
  · simp [c84, hneg, ho, hk]
  · have hneg2 : ¬ o ≤ t - 1 := by omega
    simp [c84, hneg, hneg2, h2]

/-- Run 1: `t <= o <= m + 1 + t` gives `- b`. -/
theorem X85_r1 {t k o : Int} (ht : 4 ≤ t) (h1 : t ≤ o) (h2 : o ≤ m84 t + 1 + t) :
    X84 t k o = 7 * o - 7 * m84 t - 1 - b84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hneg : ¬ o ≤ m84 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  simp [X84, hneg, hneg2, h2]

theorem c85_r1 {t k o : Int} (ht : 4 ≤ t) (h1 : t ≤ o) (h2 : o ≤ m84 t + 1 + t) :
    c84 t k o = -(8) * o + 8 * m84 t - 2 + a84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hneg : ¬ o ≤ m84 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  simp [c84, hneg, hneg2, h2]

/-- Run 2: `2t - 1 <= o <= m + 1 + 2t`. -/
theorem X85_r2 {t k o : Int} (ht : 4 ≤ t) (h1 : 2 * t - 1 ≤ o) (h2 : o ≤ m84 t + 1 + 2 * t) :
    X84 t k o = 7 * o - 7 * m84 t - 1 - 2 * b84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hnegall : (¬ o ≤ m84 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m84 t + 1 + t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3⟩
  simp [X84, hneg, hneg2, hneg3, h2]

theorem c85_r2 {t k o : Int} (ht : 4 ≤ t) (h1 : 2 * t - 1 ≤ o) (h2 : o ≤ m84 t + 1 + 2 * t) :
    c84 t k o = -(8) * o + 8 * m84 t - 2 + 2 * a84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hnegall : (¬ o ≤ m84 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m84 t + 1 + t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3⟩
  simp [c84, hneg, hneg2, hneg3, h2]

/-- Run 3: `3t - 1 <= o <= m + 1 + 3t`. -/
theorem X85_r3 {t k o : Int} (ht : 4 ≤ t) (h1 : 3 * t - 1 ≤ o) (h2 : o ≤ m84 t + 1 + 3 * t) :
    X84 t k o = 7 * o - 7 * m84 t - 1 - 3 * b84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hnegall : (¬ o ≤ m84 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m84 t + 1 + t) ∧ (¬ o ≤ m84 t + 1 + 2 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4⟩
  simp [X84, hneg, hneg2, hneg3, hneg4, h2]

theorem c85_r3 {t k o : Int} (ht : 4 ≤ t) (h1 : 3 * t - 1 ≤ o) (h2 : o ≤ m84 t + 1 + 3 * t) :
    c84 t k o = -(8) * o + 8 * m84 t - 2 + 3 * a84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hnegall : (¬ o ≤ m84 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m84 t + 1 + t) ∧ (¬ o ≤ m84 t + 1 + 2 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4⟩
  simp [c84, hneg, hneg2, hneg3, hneg4, h2]

/-- Run 4: `4t - 1 <= o <= m + 1 + 4t`. -/
theorem X85_r4 {t k o : Int} (ht : 4 ≤ t) (h1 : 4 * t - 1 ≤ o) (h2 : o ≤ m84 t + 1 + 4 * t) :
    X84 t k o = 7 * o - 7 * m84 t - 1 - 4 * b84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hnegall : (¬ o ≤ m84 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m84 t + 1 + t) ∧ (¬ o ≤ m84 t + 1 + 2 * t) ∧ (¬ o ≤ m84 t + 1 + 3 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5⟩
  simp [X84, hneg, hneg2, hneg3, hneg4, hneg5, h2]

theorem c85_r4 {t k o : Int} (ht : 4 ≤ t) (h1 : 4 * t - 1 ≤ o) (h2 : o ≤ m84 t + 1 + 4 * t) :
    c84 t k o = -(8) * o + 8 * m84 t - 2 + 4 * a84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hnegall : (¬ o ≤ m84 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m84 t + 1 + t) ∧ (¬ o ≤ m84 t + 1 + 2 * t) ∧ (¬ o ≤ m84 t + 1 + 3 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5⟩
  simp [c84, hneg, hneg2, hneg3, hneg4, hneg5, h2]

/-- Run 5: `5t - 1 <= o <= m + 1 + 5t`. -/
theorem X85_r5 {t k o : Int} (ht : 4 ≤ t) (h1 : 5 * t - 1 ≤ o) (h2 : o ≤ m84 t + 1 + 5 * t) :
    X84 t k o = 7 * o - 7 * m84 t - 1 - 5 * b84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hnegall : (¬ o ≤ m84 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m84 t + 1 + t) ∧ (¬ o ≤ m84 t + 1 + 2 * t) ∧ (¬ o ≤ m84 t + 1 + 3 * t) ∧ (¬ o ≤ m84 t + 1 + 4 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5, hneg6⟩
  simp [X84, hneg, hneg2, hneg3, hneg4, hneg5, hneg6, h2]

theorem c85_r5 {t k o : Int} (ht : 4 ≤ t) (h1 : 5 * t - 1 ≤ o) (h2 : o ≤ m84 t + 1 + 5 * t) :
    c84 t k o = -(8) * o + 8 * m84 t - 2 + 5 * a84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hnegall : (¬ o ≤ m84 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m84 t + 1 + t) ∧ (¬ o ≤ m84 t + 1 + 2 * t) ∧ (¬ o ≤ m84 t + 1 + 3 * t) ∧ (¬ o ≤ m84 t + 1 + 4 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5, hneg6⟩
  simp [c84, hneg, hneg2, hneg3, hneg4, hneg5, hneg6, h2]

/-- Run 6: `6t - 1 <= o <= m + 1 + 6t` gives `- 6b` (top run of the q = 6
staircase, absent from the q = 5 reference). -/
theorem X85_r6 {t k o : Int} (ht : 4 ≤ t) (h1 : 6 * t - 1 ≤ o) (h2 : o ≤ m84 t + 1 + 6 * t) :
    X84 t k o = 7 * o - 7 * m84 t - 1 - 6 * b84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hnegall : (¬ o ≤ m84 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m84 t + 1 + t) ∧
      (¬ o ≤ m84 t + 1 + 2 * t) ∧ (¬ o ≤ m84 t + 1 + 3 * t) ∧
      (¬ o ≤ m84 t + 1 + 4 * t) ∧ (¬ o ≤ m84 t + 1 + 5 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7⟩
  simp [X84, hneg, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, h2]

theorem c85_r6 {t k o : Int} (ht : 4 ≤ t) (h1 : 6 * t - 1 ≤ o) (h2 : o ≤ m84 t + 1 + 6 * t) :
    c84 t k o = -(8) * o + 8 * m84 t - 2 + 6 * a84 t := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hnegall : (¬ o ≤ m84 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m84 t + 1 + t) ∧
      (¬ o ≤ m84 t + 1 + 2 * t) ∧ (¬ o ≤ m84 t + 1 + 3 * t) ∧
      (¬ o ≤ m84 t + 1 + 4 * t) ∧ (¬ o ≤ m84 t + 1 + 5 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7⟩
  simp [c84, hneg, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, h2]

/-! ## 2. Independent single-step phi-advance lemmas `case85_<D>_b<k>_<run>` -/


theorem case85_E_b1_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 4 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1 + 4 * t) (h3 : (L - 1 * (7 * t - 1) + 4 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .east) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .east) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .east) c).1 =
      addPoint (phi84 t L) (u34 (turn c .east)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m84 t + 1 + 4 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r4 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
          c85_r4 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
          X85_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + 4 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r4 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r4 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_E_b1_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 5 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1 + 5 * t) (h3 : (L - 1 * (7 * t - 1) + 5 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .east) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .east) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .east) c).1 =
      addPoint (phi84 t L) (u34 (turn c .east)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m84 t + 1 + 5 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r5 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
          c85_r5 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
          X85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + 5 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r5 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r5 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_E_b1_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 6 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1 + 6 * t) (h3 : (L - 1 * (7 * t - 1) + 6 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .east) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .east) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .east) c).1 =
      addPoint (phi84 t L) (u34 (turn c .east)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r6 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
          X85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r6 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_E_b2_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 0 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1) (h3 : (L - 2 * (7 * t - 1)) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .east) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .east) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .east) c).1 =
      addPoint (phi84 t L) (u34 (turn c .east)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_le (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h2',
          c85_le (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h2',
          X85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
          c85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 3 := k84_r3 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + (7 * t - 1) - 3 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 3 * (7 * t - 1) ≤ m84 t + 1 := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 3 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 3) (o := L + (7 * t - 1) - 3 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_le (t := t) (k := 3) (o := L + (7 * t - 1) - 3 * (7 * t - 1)) ht h2',
          c85_le (t := t) (k := 3) (o := L + (7 * t - 1) - 3 * (7 * t - 1)) ht h2',
          X85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
          c85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_E_b2_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : t ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + t) (h3 : (L - 2 * (7 * t - 1) + t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .east) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .east) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .east) c).1 =
      addPoint (phi84 t L) (u34 (turn c .east)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r1 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r1 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r1 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r1 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      by_cases hle : (L - 2 * (7 * t - 1)) ≤ m84 t + t
      · 
        clear hleg
        have hk' : k84 t (L + (7 * t - 1)) = 3 := k84_r3 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega)
        have ho : o84 t L = (L - 2 * (7 * t - 1)) := by simp [o84, hk, b84]
        have ho' : o84 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 3 * (7 * t - 1)) := by simp [o84, hk', b84]
        have hu : u34 (turn true .east) = (0, 1) := rfl
        rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 3) (o := (L + (7 * t - 1) - 3 * (7 * t - 1))) hk' ho',
            phi84_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (7 * t - 1))) hk ho]
        rw [X85_r1 (t := t) (k := 3) (o := (L + (7 * t - 1) - 3 * (7 * t - 1))) ht (by omega) (by omega),
            c85_r1 (t := t) (k := 3) (o := (L + (7 * t - 1) - 3 * (7 * t - 1))) ht (by omega) (by omega),
            X85_r1 (t := t) (k := 2) (o := (L - 2 * (7 * t - 1))) ht h1 h2,
            c85_r1 (t := t) (k := 2) (o := (L - 2 * (7 * t - 1))) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 hmle hmge
        simp only [b84, a84, addPoint]
        apply Prod.ext <;> omega
      · exfalso
        omega

theorem case85_E_b2_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 2 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + 2 * t) (h3 : (L - 2 * (7 * t - 1) + 2 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .east) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .east) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .east) c).1 =
      addPoint (phi84 t L) (u34 (turn c .east)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 2 * t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r2 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r2 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r2 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r2 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_E_b2_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 3 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + 3 * t) (h3 : (L - 2 * (7 * t - 1) + 3 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .east) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .east) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .east) c).1 =
      addPoint (phi84 t L) (u34 (turn c .east)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 3 * t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r3 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r3 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r3 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r3 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_E_b2_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 4 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + 4 * t) (h3 : (L - 2 * (7 * t - 1) + 4 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .east) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .east) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .east) c).1 =
      addPoint (phi84 t L) (u34 (turn c .east)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 4 * t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r4 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r4 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r4 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r4 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_E_b2_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 5 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + 5 * t) (h3 : (L - 2 * (7 * t - 1) + 5 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .east) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .east) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .east) c).1 =
      addPoint (phi84 t L) (u34 (turn c .east)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 5 * t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r5 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r5 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r5 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r5 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_E_b2_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 6 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + 6 * t) (h3 : (L - 2 * (7 * t - 1) + 6 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .east) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .east) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .east) c).1 =
      addPoint (phi84 t L) (u34 (turn c .east)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r6 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r6 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r6 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_E_b3_A_m2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 3) (h1 : 0 ≤ L - 3 * (7 * t - 1)) (h2 : L - 3 * (7 * t - 1) ≤ m84 t + 2) (h3 : (L - 3 * (7 * t - 1)) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .east) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .east) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .east) c).1 =
      addPoint (phi84 t L) (u34 (turn c .east)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      by_cases hle : (L - 3 * (7 * t - 1)) ≤ m84 t + 1
      · 
        clear hleg
        have hk' : k84 t (L + -(7 * t - 1)) = 2 := k84_r2 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
        have ho : o84 t L = (L - 3 * (7 * t - 1)) := by simp [o84, hk, b84]
        have ho' : o84 t (L + -(7 * t - 1)) = (L + -(7 * t - 1) - 2 * (7 * t - 1)) := by simp [o84, hk', b84]
        have hu : u34 (turn false .east) = (0, -1) := rfl
        rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 2) (o := (L + -(7 * t - 1) - 2 * (7 * t - 1))) hk' ho',
            phi84_reduce (t := t) (L := L) (k := 3) (o := (L - 3 * (7 * t - 1))) hk ho]
        rw [X85_le (t := t) (k := 2) (o := (L + -(7 * t - 1) - 2 * (7 * t - 1))) ht (by omega),
            c85_le (t := t) (k := 2) (o := (L + -(7 * t - 1) - 2 * (7 * t - 1))) ht (by omega),
            X85_r0hi (t := t) (k := 3) (o := (L - 3 * (7 * t - 1))) ht (by omega) h2,
            c85_r0hi (t := t) (k := 3) (o := (L - 3 * (7 * t - 1))) ht (by omega) h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 hmle hmge
        simp only [b84, a84, addPoint]
        apply Prod.ext <;> omega
      · 
        clear hleg
        have hk' : k84 t (L + -(7 * t - 1)) = 2 := k84_r2 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
        have ho : o84 t L = (L - 3 * (7 * t - 1)) := by simp [o84, hk, b84]
        have ho' : o84 t (L + -(7 * t - 1)) = (L + -(7 * t - 1) - 2 * (7 * t - 1)) := by simp [o84, hk', b84]
        have hu : u34 (turn false .east) = (0, -1) := rfl
        rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 2) (o := (L + -(7 * t - 1) - 2 * (7 * t - 1))) hk' ho',
            phi84_reduce (t := t) (L := L) (k := 3) (o := (L - 3 * (7 * t - 1))) hk ho]
        rw [X85_r0hi (t := t) (k := 2) (o := (L + -(7 * t - 1) - 2 * (7 * t - 1))) ht (by omega) (by omega),
            c85_r0hi (t := t) (k := 2) (o := (L + -(7 * t - 1) - 2 * (7 * t - 1))) ht (by omega) (by omega),
            X85_r0hi (t := t) (k := 3) (o := (L - 3 * (7 * t - 1))) ht (by omega) h2,
            c85_r0hi (t := t) (k := 3) (o := (L - 3 * (7 * t - 1))) ht (by omega) h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 hmle hmge
        simp only [b84, a84, addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_E_b3_B {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 3) (h1 : t ≤ L - 3 * (7 * t - 1)) (h2 : L - 3 * (7 * t - 1) ≤ t + m84 t) (h3 : (L - 3 * (7 * t - 1) + t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .east) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .east) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .east) c).1 =
      addPoint (phi84 t L) (u34 (turn c .east)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 2 := k84_r2 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + -(7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + t := by omega
      have ho : o84 t L = L - 3 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 2) (o := L + -(7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 3) (o := L - 3 * (7 * t - 1)) hk ho]
      rw [X85_r1 (t := t) (k := 2) (o := L + -(7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r1 (t := t) (k := 2) (o := L + -(7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_r1 (t := t) (k := 3) (o := L - 3 * (7 * t - 1)) ht h1 (by omega),
          c85_r1 (t := t) (k := 3) (o := L - 3 * (7 * t - 1)) ht h1 (by omega),
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_N_b1_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 0 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1) (h3 : (L - 1 * (7 * t - 1)) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r1 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r1 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
          c85_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_N_b1_tm1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : L - 1 * (7 * t - 1) = t - 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + 2 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r2 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r2 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_r1lo (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht (by omega) (by omega) (by omega),
          c85_r1lo (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht (by omega) (by omega) (by omega),
          hu]
      clear hk hk' ho ho' hu h1 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_N_b1_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : t ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1 + t) (h3 : (L - 1 * (7 * t - 1) + t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + 2 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r2 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r2 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m84 t + 1 := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_le (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h2',
          c85_le (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h2',
          X85_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_N_b1_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 5 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1 + 5 * t) (h3 : (L - 1 * (7 * t - 1) + 5 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r6 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m84 t + 1 + 4 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r4 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          c85_r4 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          X85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_N_b1_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 6 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1 + 6 * t) (h3 : (L - 1 * (7 * t - 1) + 6 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 3 := k84_r3 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + (8 * t - 1) - 3 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 3 * (7 * t - 1) ≤ m84 t + 2 := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 3 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r0hi (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht (by omega) h2',
          c85_r0hi (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht (by omega) h2',
          X85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m84 t + 1 + 5 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r5 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          c85_r5 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          X85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_N_b2_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 0 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1) (h3 : (L - 2 * (7 * t - 1)) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 3 := k84_r3 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega)
      have h1' : t ≤ L + (8 * t - 1) - 3 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 3 * (7 * t - 1) ≤ t + m84 t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 3 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r1 (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht h1' (by omega),
          c85_r1 (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht h1' (by omega),
          X85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
          c85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r6 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          X85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
          c85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_N_b2_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : t ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + t) (h3 : (L - 2 * (7 * t - 1) + t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_le (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h2',
          c85_le (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h2',
          X85_r1 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r1 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_N_b2_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 2 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + 2 * t) (h3 : (L - 2 * (7 * t - 1) + 2 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r1 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r1 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r2 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r2 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_N_b2_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 3 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + 3 * t) (h3 : (L - 2 * (7 * t - 1) + 3 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 2 * t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r2 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r2 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r3 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r3 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_N_b2_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 4 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + 4 * t) (h3 : (L - 2 * (7 * t - 1) + 4 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 3 * t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r3 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r3 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r4 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r4 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_N_b2_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 5 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + 5 * t) (h3 : (L - 2 * (7 * t - 1) + 5 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 4 * t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r4 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r4 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r5 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r5 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_N_b2_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 6 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + 6 * t) (h3 : (L - 2 * (7 * t - 1) + 6 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 5 * t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r5 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r5 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r6 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r6 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_N_b3_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 3) (h1 : 0 ≤ L - 3 * (7 * t - 1)) (h2 : L - 3 * (7 * t - 1) ≤ m84 t + 1) (h3 : (L - 3 * (7 * t - 1)) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L - 3 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 3) (o := L - 3 * (7 * t - 1)) hk ho]
      rw [X85_r6 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_le (t := t) (k := 3) (o := L - 3 * (7 * t - 1)) ht h2,
          c85_le (t := t) (k := 3) (o := L - 3 * (7 * t - 1)) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_N_b3_B {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 3) (h1 : t ≤ L - 3 * (7 * t - 1)) (h2 : L - 3 * (7 * t - 1) ≤ t + m84 t) (h3 : (L - 3 * (7 * t - 1) + t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .north) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .north) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .north) c).1 =
      addPoint (phi84 t L) (u34 (turn c .north)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 2 := k84_r2 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + -(8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 2 * (7 * t - 1) ≤ m84 t - 1 := by omega
      have ho : o84 t L = L - 3 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 2) (o := L + -(8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 3) (o := L - 3 * (7 * t - 1)) hk ho]
      rw [X85_le (t := t) (k := 2) (o := L + -(8 * t - 1) - 2 * (7 * t - 1)) ht (by omega),
          c85_le (t := t) (k := 2) (o := L + -(8 * t - 1) - 2 * (7 * t - 1)) ht (by omega),
          X85_r1 (t := t) (k := 3) (o := L - 3 * (7 * t - 1)) ht h1 (by omega),
          c85_r1 (t := t) (k := 3) (o := L - 3 * (7 * t - 1)) ht h1 (by omega),
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_W_b0_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : 0 ≤ L) (h2 : L ≤ m84 t + 1) (h3 : (L) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .west) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .west) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .west) c).1 =
      addPoint (phi84 t L) (u34 (turn c .west)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + (7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_le (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h2',
          c85_le (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h2',
          X85_le (t := t) (k := 0) (o := L) ht h2,
          c85_le (t := t) (k := 0) (o := L) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_W_b0_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : t - 1 ≤ L) (h2 : L ≤ m84 t + 1 + t) (h3 : (L + t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .west) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .west) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .west) c).1 =
      addPoint (phi84 t L) (u34 (turn c .west)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      by_cases hle : L ≤ t - 1
      · 
        clear hleg
        have hk' : k84 t (L + (7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
        have ho : o84 t L = L := by simp [o84, hk, b84]
        have ho' : o84 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 1 * (7 * t - 1)) := by simp [o84, hk', b84]
        have hu : u34 (turn false .west) = (0, 1) := rfl
        rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := (L + (7 * t - 1) - 1 * (7 * t - 1))) hk' ho',
            phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X85_r1lo (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (7 * t - 1))) ht (by omega) (by omega) (by omega),
            c85_r1lo (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (7 * t - 1))) ht (by omega) (by omega) (by omega),
            X85_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2,
            c85_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 hmle hmge
        simp only [b84, a84, addPoint]
        apply Prod.ext <;> omega
      · 
        clear hleg
        have hk' : k84 t (L + (7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
        have ho : o84 t L = L := by simp [o84, hk, b84]
        have ho' : o84 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 1 * (7 * t - 1)) := by simp [o84, hk', b84]
        have hu : u34 (turn false .west) = (0, 1) := rfl
        rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := (L + (7 * t - 1) - 1 * (7 * t - 1))) hk' ho',
            phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X85_r1 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (7 * t - 1))) ht (by omega) (by omega),
            c85_r1 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (7 * t - 1))) ht (by omega) (by omega),
            X85_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2,
            c85_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 hmle hmge
        simp only [b84, a84, addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_W_b0_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : 2 * t - 1 ≤ L) (h2 : L ≤ m84 t + 1 + 2 * t) (h3 : (L + 2 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .west) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .west) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .west) c).1 =
      addPoint (phi84 t L) (u34 (turn c .west)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + (7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 2 * t := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_r2 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r2 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r2 (t := t) (k := 0) (o := L) ht h1 h2,
          c85_r2 (t := t) (k := 0) (o := L) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_W_b0_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : 3 * t - 1 ≤ L) (h2 : L ≤ m84 t + 1 + 3 * t) (h3 : (L + 3 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .west) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .west) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .west) c).1 =
      addPoint (phi84 t L) (u34 (turn c .west)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + (7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 3 * t := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_r3 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r3 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r3 (t := t) (k := 0) (o := L) ht h1 h2,
          c85_r3 (t := t) (k := 0) (o := L) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_W_b0_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : 4 * t - 1 ≤ L) (h2 : L ≤ m84 t + 1 + 4 * t) (h3 : (L + 4 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .west) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .west) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .west) c).1 =
      addPoint (phi84 t L) (u34 (turn c .west)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + (7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 4 * t := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_r4 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r4 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r4 (t := t) (k := 0) (o := L) ht h1 h2,
          c85_r4 (t := t) (k := 0) (o := L) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_W_b0_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : 5 * t - 1 ≤ L) (h2 : L ≤ m84 t + 1 + 5 * t) (h3 : (L + 5 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .west) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .west) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .west) c).1 =
      addPoint (phi84 t L) (u34 (turn c .west)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + (7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 5 * t := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_r5 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r5 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r5 (t := t) (k := 0) (o := L) ht h1 h2,
          c85_r5 (t := t) (k := 0) (o := L) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_W_b0_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : 6 * t - 1 ≤ L) (h2 : L ≤ m84 t + 1 + 6 * t) (h3 : (L + 6 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .west) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .west) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .west) c).1 =
      addPoint (phi84 t L) (u34 (turn c .west)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + (7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_r6 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r6 (t := t) (k := 0) (o := L) ht h1 h2,
          c85_r6 (t := t) (k := 0) (o := L) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_W_b1_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 0 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1) (h3 : (L - 1 * (7 * t - 1)) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .west) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .west) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .west) c).1 =
      addPoint (phi84 t L) (u34 (turn c .west)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_le (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h2',
          c85_le (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h2',
          X85_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
          c85_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m84 t + 1 := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_le (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h2',
          c85_le (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h2',
          X85_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
          c85_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_W_b1_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 4 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1 + 4 * t) (h3 : (L - 1 * (7 * t - 1) + 4 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .west) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .west) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .west) c).1 =
      addPoint (phi84 t L) (u34 (turn c .west)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + 4 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r4 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r4 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m84 t + 1 + 4 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r4 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
          c85_r4 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
          X85_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_W_b1_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 5 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1 + 5 * t) (h3 : (L - 1 * (7 * t - 1) + 5 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .west) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .west) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .west) c).1 =
      addPoint (phi84 t L) (u34 (turn c .west)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + 5 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r5 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r5 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m84 t + 1 + 5 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r5 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
          c85_r5 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
          X85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_W_b1_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 6 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1 + 6 * t) (h3 : (L - 1 * (7 * t - 1) + 6 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .west) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .west) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .west) c).1 =
      addPoint (phi84 t L) (u34 (turn c .west)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r6 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r6 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
          X85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_W_b2_A_mm1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 0 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t - 1) (h3 : (L - 2 * (7 * t - 1)) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .west) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .west) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .west) c).1 =
      addPoint (phi84 t L) (u34 (turn c .west)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (7 * t - 1)) = 3 := k84_r3 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + (7 * t - 1) - 3 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 3 * (7 * t - 1) ≤ m84 t + 1 := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (7 * t - 1)) = L + (7 * t - 1) - 3 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      rw [phi84_reduce (t := t) (L := L + (7 * t - 1)) (k := 3) (o := L + (7 * t - 1) - 3 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_le (t := t) (k := 3) (o := L + (7 * t - 1) - 3 * (7 * t - 1)) ht h2',
          c85_le (t := t) (k := 3) (o := L + (7 * t - 1) - 3 * (7 * t - 1)) ht h2',
          X85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht (by omega),
          c85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht (by omega),
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(7 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      rw [phi84_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_le (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h2',
          c85_le (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h2',
          X85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht (by omega),
          c85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht (by omega),
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b0_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : 0 ≤ L) (h2 : L ≤ m84 t + 1) (h3 : (L) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + (8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + t := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_r1 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r1 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_le (t := t) (k := 0) (o := L) ht h2,
          c85_le (t := t) (k := 0) (o := L) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b0_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : t - 1 ≤ L) (h2 : L ≤ m84 t + 1 + t) (h3 : (L + t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + (8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 2 * t := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_r2 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r2 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2,
          c85_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b0_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : 2 * t - 1 ≤ L) (h2 : L ≤ m84 t + 1 + 2 * t) (h3 : (L + 2 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + (8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 3 * t := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_r3 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r3 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r2 (t := t) (k := 0) (o := L) ht h1 h2,
          c85_r2 (t := t) (k := 0) (o := L) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b0_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : 3 * t - 1 ≤ L) (h2 : L ≤ m84 t + 1 + 3 * t) (h3 : (L + 3 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + (8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 4 * t := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_r4 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r4 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r3 (t := t) (k := 0) (o := L) ht h1 h2,
          c85_r3 (t := t) (k := 0) (o := L) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b0_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : 4 * t - 1 ≤ L) (h2 : L ≤ m84 t + 1 + 4 * t) (h3 : (L + 4 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + (8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 5 * t := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_r5 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r5 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r4 (t := t) (k := 0) (o := L) ht h1 h2,
          c85_r4 (t := t) (k := 0) (o := L) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b0_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : 5 * t - 1 ≤ L) (h2 : L ≤ m84 t + 1 + 5 * t) (h3 : (L + 5 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + (8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_r6 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
          X85_r5 (t := t) (k := 0) (o := L) ht h1 h2,
          c85_r5 (t := t) (k := 0) (o := L) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b0_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 0) (h1 : 6 * t - 1 ≤ L) (h2 : L ≤ m84 t + 1 + 6 * t) (h3 : (L + 6 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 := by omega
      have ho : o84 t L = L := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
      rw [X85_le (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h2',
          c85_le (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h2',
          X85_r6 (t := t) (k := 0) (o := L) ht h1 h2,
          c85_r6 (t := t) (k := 0) (o := L) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b1_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 0 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1) (h3 : (L - 1 * (7 * t - 1)) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r1 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r1 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
          c85_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b1_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : t ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1 + t) (h3 : (L - 1 * (7 * t - 1) + t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m84 t + 1 := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_le (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h2',
          c85_le (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h2',
          X85_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + 2 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r2 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r2 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b1_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 5 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1 + 5 * t) (h3 : (L - 1 * (7 * t - 1) + 5 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m84 t + 1 + 4 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r4 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          c85_r4 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          X85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 2 := k84_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r6 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
          X85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b1_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 1) (h1 : 6 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m84 t + 1 + 6 * t) (h3 : (L - 1 * (7 * t - 1) + 6 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m84 t + 1 + 5 * t := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r5 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          c85_r5 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          X85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 3 := k84_r3 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + (8 * t - 1) - 3 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 3 * (7 * t - 1) ≤ m84 t + 2 := by omega
      have ho : o84 t L = L - 1 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 3 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
      rw [X85_r0hi (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht (by omega) h2',
          c85_r0hi (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht (by omega) h2',
          X85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          c85_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b2_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : 0 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1) (h3 : (L - 2 * (7 * t - 1)) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r6 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          X85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
          c85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + (8 * t - 1)) = 3 := k84_r3 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega)
      have h1' : t ≤ L + (8 * t - 1) - 3 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 3 * (7 * t - 1) ≤ t + m84 t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + (8 * t - 1)) = L + (8 * t - 1) - 3 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + (8 * t - 1)) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r1 (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht h1' (by omega),
          c85_r1 (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht h1' (by omega),
          X85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
          c85_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega

theorem case85_S_b2_eq {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : L - 2 * (7 * t - 1) = m84 t + 2) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 0 := k84_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m84 t + 1 + 6 * t := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_r6 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          c85_r6 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
          X85_r0hi (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht (by omega) (by omega),
          c85_r0hi (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht (by omega) (by omega),
          hu]
      clear hk hk' ho ho' hu h1 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega

theorem case85_S_b2_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k84 t L = 2) (h1 : t ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m84 t + 1 + t) (h3 : (L - 2 * (7 * t - 1) + t) % 2 = 0) (hleg : 0 ≤ (succPQ (a84 t) (b84 t) (L, .south) c).1 ∧       (succPQ (a84 t) (b84 t) (L, .south) c).1 ≤ cap84 t) :
    phi84 t (succPQ (a84 t) (b84 t) (L, .south) c).1 =
      addPoint (phi84 t L) (u34 (turn c .south)) := by
  have hmle : m84 t ≤ t - 3 := m84_le ht
  have hmge : 0 ≤ m84 t := m84_nonneg ht
  obtain ⟨ze, hme⟩ := m84_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k84 t (L + -(8 * t - 1)) = 1 := k84_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m84 t + 1 := by omega
      have ho : o84 t L = L - 2 * (7 * t - 1) := by simp [o84, hk, b84]
      have ho' : o84 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o84, hk', b84]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      rw [phi84_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
          phi84_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
      rw [X85_le (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h2',
          c85_le (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h2',
          X85_r1 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          c85_r1 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
          hu]
      clear hk hk' ho ho' hu h1 h2 h3 h1' h2' hmle hmge hme ze
      simp only [b84, a84, addPoint]
      apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a84 t) (b84 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap84] at hleg
      exfalso
      omega


/-! ## 3. OPEN: universal step, no-drift, and the sharp excess bound -/

/-- OPEN.  The universal single-step POTENTIAL-ADVANCE + MEMBERSHIP closure for
the q = 6 family.  The potential-advance half is closed by the `case85_*`
lemmas above; the membership half (and the dispatch over all classes) is left
open. -/
def caseI85_step_open : Prop :=
  ∀ {t L : Int} {d : Direction} {c : Bool},
    4 ≤ t →
    0 ≤ (succPQ (a84 t) (b84 t) (L, d) c).1 →
    (succPQ (a84 t) (b84 t) (L, d) c).1 ≤ cap84 t →
    pred84 t L d →
    pred84 t (succPQ (a84 t) (b84 t) (L, d) c).1 (succPQ (a84 t) (b84 t) (L, d) c).2 ∧
      phi84 t (succPQ (a84 t) (b84 t) (L, d) c).1 =
        addPoint (phi84 t L) (u34 (turn c d))

/-- OPEN.  No drift at depth `cap84 t`. -/
def caseI85_no_drift_open : Prop :=
  ∀ {t : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat} {H : Int},
    4 ≤ t → H ≤ cap84 t →
    wordTrace w (n0 + P) =
      (addPoint (7*t-1, -(8*t-1)) (wordPos w n0), (wordTrace w n0).2) →
    (wordTrace w n0).2 = .east →
    lvl (8*t-1) (7*t-1) (wordPos w n0) = M →
    (∀ m, lvl (8*t-1) (7*t-1) (wordPos w m) ≤ M) →
    (∀ m, M - H ≤ lvl (8*t-1) (7*t-1) (wordPos w m)) → False

/-- OPEN.  The sharp linear excess bound for q = 6. -/
def caseI85_q6_full_linear_excess_open : Prop :=
  ∀ {t : Int} {P : Nat} {w : Nat → Bool} {M H : Int},
    4 ≤ t → ConsistentWord P w → wordDrift P w = (7*t-1, -(8*t-1)) →
    (∃ i, i < P ∧ lvl (8*t-1) (7*t-1) (wordPos w i) = M) →
    (∀ j, j < P → lvl (8*t-1) (7*t-1) (wordPos w j) ≤ M) →
    (∀ m, M - H ≤ lvl (8*t-1) (7*t-1) (wordPos (repeatWord P w) m)) →
    22 * t - 4 + 2 * ((t - 1) / 2) ≤ H

/-! ## 4. Axiom audit -/

theorem a84_ext_spec (t : Int) : a84 t = 8 * t - 1 := rfl
theorem b84_ext_spec (t : Int) : b84 t = 7 * t - 1 := rfl

#print axioms X85_r0hi
#print axioms X85_r1lo
#print axioms X85_r6
#print axioms c85_r6

#print axioms LangtonsAnt.CaseI85.case85_E_b1_r6
#print axioms LangtonsAnt.CaseI85.case85_W_b0_r1
#print axioms LangtonsAnt.CaseI85.case85_S_b0_r6
#print axioms LangtonsAnt.CaseI85.caseI85_step_open
#print axioms LangtonsAnt.CaseI85.caseI85_no_drift_open
#print axioms LangtonsAnt.CaseI85.caseI85_q6_full_linear_excess_open
#print axioms LangtonsAnt.CaseI85.a84_ext_spec
#print axioms LangtonsAnt.CaseI85.b84_ext_spec

end CaseI85
end LangtonsAnt