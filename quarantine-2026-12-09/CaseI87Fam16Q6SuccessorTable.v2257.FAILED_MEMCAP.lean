/-
CaseI87Fam16Q6SuccessorTable.lean -- pure-kernel successor-table closure for
the SIXTEENTH Case I family (q = 6, r = t - 1), research track D.

Mission.  Close the sharp linear excess bound for the q = 6 Case I family.

    Fam16  (a, b) = (8t - 1, 7t - 1),  t >= 4,   q = b div t = 6,  r = t - 1,

i.e. the ladder rule `(a,b) = (c*t-1, (c-1)*t-1)` with `c = n - 8` gives
c = 8 -> n = 16, so this is the 16th Case I family (the q = 5 family
`(7t-1, 6t-1)` was the 15th).  The excess law, measured by BFS for
t = 4..14 (both parities), is  E(t) = 2*floor((t-1)/2) - 1,  i.e.

    a + 2b + E(t) = 22t - 4 + 2*((t-1)/2) <= H.

STRATEGY (identical to CaseI82Fam14ClosureCaseSplit.lean, q = 5).  The level
walk at boundary depth `cap87 t = a + 2b + m87 t` (`m87 t = 2*((t-1)/2) - 2`)
is an explicit FINITE SUCCESSOR TABLE over a modulo-free offset encoding.  Every
reachable state at that depth is one of 64 atomic classes

    (heading d, band k ∈ {0,1,2,3}, offset run j)  with  o = L - k*b
    and an interval   lo <= o <= hi   plus a parity tag  (o + c*t) % 2 = eps.

Each class is closed by a standalone pure-linear lemma `fam16_case_<i>` (omega
only on Int linear arithmetic).  `phi87_step` dispatches to them.  The cover
lemma `caseI87_class_covers`, then `no_drift_of_depth_cap87`, then the headline
`caseI87_q6_full_linear_excess`.

The 64-class table (verified against a Python BFS for t = 4..14, both parities):

  east   : 6 runs in band 1, A + 6 runs in band 2, A + B in band 3   (15)
  north  : A + tm1 + 6 runs in band 1, A + 6 runs in band 2, A + B   (17)
  west   : A + 6 runs in band 0, A + 6 runs in band 1, A in band 2   (15)
  south  : A + 6 runs in band 0, A + 6 runs in band 1, A + eq + r1   (17)

The potential is the Round-78 staircase with q = 6:

    phi(L) = (X(k,o), k + c(k,o)),
    X = 7o - 7m - 1 - b*j,   c = -8o + 8m - 2 + a*j.

Everything below is pure kernel: no `sorry`, no `axiom`, no `native_decide`, no
`Lean.ofReduceBool`, no `opaque`, no `unsafe`, no `implemented_by`.  `decide` is
used only on closed numerals in the sanity witnesses.

Gate:

  cd /root/langtonsant/scratch-codex/persist-d
  export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
  /usr/local/bin/lean -M1536 -DwarningAsError=true CaseI87Fam16Q6SuccessorTable.lean
-/

import Structural34Q1

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace CaseI87

open Structural29 Structural30 Structural31 Structural32 Structural33Pot Structural34Q1

/-! ## 1. Parameters, potential and helpers -/

def a87 (t : Int) : Int := 8 * t - 1
def b87 (t : Int) : Int := 7 * t - 1
def m87 (t : Int) : Int := 2 * ((t - 1) / 2) - 2
def cap87 (t : Int) : Int := 22 * t - 3 + m87 t

/-- The band `k = L / b` (`b = 7t - 1`), a step function with linear cuts. -/
def k87 (t L : Int) : Int :=
  if L ≤ 7 * t - 2 then 0
  else if L ≤ 14 * t - 3 then 1
  else if L ≤ 21 * t - 4 then 2
  else 3

/-- The offset `o = L - k*b`. -/
def o87 (t L : Int) : Int := L - k87 t L * b87 t

/-- Piecewise-linear potential `phi = (X(k,o), k + c(k,o))`, the Round-78
staircase with `q = 6` (seven offset runs). -/
def X87 (t k o : Int) : Int :=
  if o ≤ m87 t + 1 then 7 * o - 7 * m87 t - 1
  else if o ≤ t - 1 then (if k ≤ 1 then 7 * o - 7 * m87 t - 1 - b87 t else 7 * o - 7 * m87 t - 1)
  else if o ≤ m87 t + 1 + t then 7 * o - 7 * m87 t - 1 - b87 t
  else if o ≤ m87 t + 1 + 2 * t then 7 * o - 7 * m87 t - 1 - 2 * b87 t
  else if o ≤ m87 t + 1 + 3 * t then 7 * o - 7 * m87 t - 1 - 3 * b87 t
  else if o ≤ m87 t + 1 + 4 * t then 7 * o - 7 * m87 t - 1 - 4 * b87 t
  else if o ≤ m87 t + 1 + 5 * t then 7 * o - 7 * m87 t - 1 - 5 * b87 t
  else 7 * o - 7 * m87 t - 1 - 6 * b87 t

def c87 (t k o : Int) : Int :=
  if o ≤ m87 t + 1 then -(8) * o + 8 * m87 t - 2
  else if o ≤ t - 1 then (if k ≤ 1 then -(8) * o + 8 * m87 t - 2 + a87 t else -(8) * o + 8 * m87 t - 2)
  else if o ≤ m87 t + 1 + t then -(8) * o + 8 * m87 t - 2 + a87 t
  else if o ≤ m87 t + 1 + 2 * t then -(8) * o + 8 * m87 t - 2 + 2 * a87 t
  else if o ≤ m87 t + 1 + 3 * t then -(8) * o + 8 * m87 t - 2 + 3 * a87 t
  else if o ≤ m87 t + 1 + 4 * t then -(8) * o + 8 * m87 t - 2 + 4 * a87 t
  else if o ≤ m87 t + 1 + 5 * t then -(8) * o + 8 * m87 t - 2 + 5 * a87 t
  else -(8) * o + 8 * m87 t - 2 + 6 * a87 t

def phi87 (t L : Int) : Point :=
  (X87 t (k87 t L) (o87 t L), k87 t L + c87 t (k87 t L) (o87 t L))

/-- Unfold `phi87` once. -/
theorem phi87_reduce {t L k o : Int} (hk : k87 t L = k) (ho : o87 t L = o) :
    phi87 t L = (X87 t k o, k + c87 t k o) := by
  simp only [phi87, hk, ho]

/-! ## 2. Band, offset and potential reduction lemmas -/

syntax "k87c" : tactic
macro_rules
  | `(tactic| k87c) => `(tactic| first | omega | rfl | (split <;> all_goals k87c))

theorem k87_r0 {t L : Int} (ht : 3 ≤ t) (h : L ≤ 7 * t - 2) : k87 t L = 0 := by
  simp only [k87]; k87c

theorem k87_r1 {t L : Int} (ht : 3 ≤ t) (h1 : 7 * t - 1 ≤ L) (h2 : L ≤ 14 * t - 3) : k87 t L = 1 := by
  simp only [k87]; k87c

theorem k87_r2 {t L : Int} (ht : 3 ≤ t) (h1 : 14 * t - 2 ≤ L) (h2 : L ≤ 21 * t - 4) : k87 t L = 2 := by
  simp only [k87]; k87c

theorem k87_r3 {t L : Int} (ht : 3 ≤ t) (h1 : 21 * t - 3 ≤ L) : k87 t L = 3 := by
  simp only [k87]; k87c

theorem m87_nonneg {t : Int} (ht : 4 ≤ t) : 0 ≤ m87 t := by
  unfold m87
  have h : 1 ≤ (t - 1) / 2 := (Int.le_ediv_iff_mul_le (by omega : (0:Int) < 2)).2 (by omega)
  omega

theorem m87_le {t : Int} (ht : 4 ≤ t) : m87 t ≤ t - 3 := by
  unfold m87
  have h : (t - 1) / 2 * 2 ≤ t - 1 := Int.ediv_mul_le (t - 1) (by omega : (2:Int) ≠ 0)
  omega

theorem m87_even {t : Int} : ∃ z : Int, m87 t = 2 * z := by
  unfold m87
  refine ⟨(t - 1) / 2 - 1, ?_⟩
  omega

theorem X87_le {t k o : Int} (ht : 4 ≤ t) (h : o ≤ m87 t + 1) : X87 t k o = 7 * o - 7 * m87 t - 1 := by
  simp [X87, h]

theorem X87_r0hi {t k o : Int} (ht : 4 ≤ t) (hk : 2 ≤ k) (h : o ≤ m87 t + 2) : X87 t k o = 7 * o - 7 * m87 t - 1 := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  by_cases ho : o ≤ m87 t + 1
  · simp [X87, ho]
  · have ho2 : o = m87 t + 2 := by omega
    have hle : o ≤ t - 1 := by omega
    have hk' : ¬ k ≤ 1 := by omega
    simp [X87, ho, hle, hk']

theorem X87_mid {t k o : Int} (ht : 4 ≤ t) (h1 : m87 t + 2 ≤ o) (h2 : o ≤ t - 1) (hk : 2 ≤ k) : X87 t k o = 7 * o - 7 * m87 t - 1 := by
  have hneg : ¬ o ≤ m87 t + 1 := by omega
  have hk' : ¬ k ≤ 1 := by omega
  simp [X87, hneg, h2, hk']

theorem X87_r1lo {t k o : Int} (ht : 4 ≤ t) (hk : k ≤ 1) (h1 : t - 1 ≤ o) (h2 : o ≤ m87 t + 1 + t) : X87 t k o = 7 * o - 7 * m87 t - 1 - b87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hneg : ¬ o ≤ m87 t + 1 := by omega
  by_cases ho : o ≤ t - 1
  · simp [X87, hneg, ho, hk]
  · have hneg2 : ¬ o ≤ t - 1 := by omega
    simp [X87, hneg, hneg2, h2]

theorem X87_r1 {t k o : Int} (ht : 4 ≤ t) (h1 : t ≤ o) (h2 : o ≤ m87 t + 1 + t) : X87 t k o = 7 * o - 7 * m87 t - 1 - b87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hneg : ¬ o ≤ m87 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  simp [X87, hneg, hneg2, h2]

theorem X87_r2 {t k o : Int} (ht : 4 ≤ t) (h1 : 2 * t - 1 ≤ o) (h2 : o ≤ m87 t + 1 + 2 * t) : X87 t k o = 7 * o - 7 * m87 t - 1 - 2 * b87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hnegall : (¬ o ≤ m87 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m87 t + 1 + t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3⟩
  simp [X87, hneg, hneg2, hneg3, h2]

theorem X87_r3 {t k o : Int} (ht : 4 ≤ t) (h1 : 3 * t - 1 ≤ o) (h2 : o ≤ m87 t + 1 + 3 * t) : X87 t k o = 7 * o - 7 * m87 t - 1 - 3 * b87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hnegall : (¬ o ≤ m87 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m87 t + 1 + t) ∧ (¬ o ≤ m87 t + 1 + 2 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4⟩
  simp [X87, hneg, hneg2, hneg3, hneg4, h2]

theorem X87_r4 {t k o : Int} (ht : 4 ≤ t) (h1 : 4 * t - 1 ≤ o) (h2 : o ≤ m87 t + 1 + 4 * t) : X87 t k o = 7 * o - 7 * m87 t - 1 - 4 * b87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hnegall : (¬ o ≤ m87 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m87 t + 1 + t) ∧ (¬ o ≤ m87 t + 1 + 2 * t) ∧ (¬ o ≤ m87 t + 1 + 3 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5⟩
  simp [X87, hneg, hneg2, hneg3, hneg4, hneg5, h2]

theorem X87_r5 {t k o : Int} (ht : 4 ≤ t) (h1 : 5 * t - 1 ≤ o) (h2 : o ≤ m87 t + 1 + 5 * t) : X87 t k o = 7 * o - 7 * m87 t - 1 - 5 * b87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hnegall : (¬ o ≤ m87 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m87 t + 1 + t) ∧ (¬ o ≤ m87 t + 1 + 2 * t) ∧ (¬ o ≤ m87 t + 1 + 3 * t) ∧ (¬ o ≤ m87 t + 1 + 4 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5, hneg6⟩
  simp [X87, hneg, hneg2, hneg3, hneg4, hneg5, hneg6, h2]

theorem X87_r6 {t k o : Int} (ht : 4 ≤ t) (h1 : 6 * t - 1 ≤ o) (h2 : o ≤ m87 t + 1 + 6 * t) : X87 t k o = 7 * o - 7 * m87 t - 1 - 6 * b87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hnegall : (¬ o ≤ m87 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m87 t + 1 + t) ∧ (¬ o ≤ m87 t + 1 + 2 * t) ∧ (¬ o ≤ m87 t + 1 + 3 * t) ∧ (¬ o ≤ m87 t + 1 + 4 * t) ∧ (¬ o ≤ m87 t + 1 + 5 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7⟩
  simp [X87, hneg, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, h2]

theorem c87_le {t k o : Int} (ht : 4 ≤ t) (h : o ≤ m87 t + 1) : c87 t k o = -(8) * o + 8 * m87 t - 2 := by
  simp [c87, h]

theorem c87_r0hi {t k o : Int} (ht : 4 ≤ t) (hk : 2 ≤ k) (h : o ≤ m87 t + 2) : c87 t k o = -(8) * o + 8 * m87 t - 2 := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  by_cases ho : o ≤ m87 t + 1
  · simp [c87, ho]
  · have ho2 : o = m87 t + 2 := by omega
    have hle : o ≤ t - 1 := by omega
    have hk' : ¬ k ≤ 1 := by omega
    simp [c87, ho, hle, hk']

theorem c87_mid {t k o : Int} (ht : 4 ≤ t) (h1 : m87 t + 2 ≤ o) (h2 : o ≤ t - 1) (hk : 2 ≤ k) : c87 t k o = -(8) * o + 8 * m87 t - 2 := by
  have hneg : ¬ o ≤ m87 t + 1 := by omega
  have hk' : ¬ k ≤ 1 := by omega
  simp [c87, hneg, h2, hk']

theorem c87_r1lo {t k o : Int} (ht : 4 ≤ t) (hk : k ≤ 1) (h1 : t - 1 ≤ o) (h2 : o ≤ m87 t + 1 + t) : c87 t k o = -(8) * o + 8 * m87 t - 2 + a87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hneg : ¬ o ≤ m87 t + 1 := by omega
  by_cases ho : o ≤ t - 1
  · simp [c87, hneg, ho, hk]
  · have hneg2 : ¬ o ≤ t - 1 := by omega
    simp [c87, hneg, hneg2, h2]

theorem c87_r1 {t k o : Int} (ht : 4 ≤ t) (h1 : t ≤ o) (h2 : o ≤ m87 t + 1 + t) : c87 t k o = -(8) * o + 8 * m87 t - 2 + a87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hneg : ¬ o ≤ m87 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  simp [c87, hneg, hneg2, h2]

theorem c87_r2 {t k o : Int} (ht : 4 ≤ t) (h1 : 2 * t - 1 ≤ o) (h2 : o ≤ m87 t + 1 + 2 * t) : c87 t k o = -(8) * o + 8 * m87 t - 2 + 2 * a87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hnegall : (¬ o ≤ m87 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m87 t + 1 + t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3⟩
  simp [c87, hneg, hneg2, hneg3, h2]

theorem c87_r3 {t k o : Int} (ht : 4 ≤ t) (h1 : 3 * t - 1 ≤ o) (h2 : o ≤ m87 t + 1 + 3 * t) : c87 t k o = -(8) * o + 8 * m87 t - 2 + 3 * a87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hnegall : (¬ o ≤ m87 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m87 t + 1 + t) ∧ (¬ o ≤ m87 t + 1 + 2 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4⟩
  simp [c87, hneg, hneg2, hneg3, hneg4, h2]

theorem c87_r4 {t k o : Int} (ht : 4 ≤ t) (h1 : 4 * t - 1 ≤ o) (h2 : o ≤ m87 t + 1 + 4 * t) : c87 t k o = -(8) * o + 8 * m87 t - 2 + 4 * a87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hnegall : (¬ o ≤ m87 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m87 t + 1 + t) ∧ (¬ o ≤ m87 t + 1 + 2 * t) ∧ (¬ o ≤ m87 t + 1 + 3 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5⟩
  simp [c87, hneg, hneg2, hneg3, hneg4, hneg5, h2]

theorem c87_r5 {t k o : Int} (ht : 4 ≤ t) (h1 : 5 * t - 1 ≤ o) (h2 : o ≤ m87 t + 1 + 5 * t) : c87 t k o = -(8) * o + 8 * m87 t - 2 + 5 * a87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hnegall : (¬ o ≤ m87 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m87 t + 1 + t) ∧ (¬ o ≤ m87 t + 1 + 2 * t) ∧ (¬ o ≤ m87 t + 1 + 3 * t) ∧ (¬ o ≤ m87 t + 1 + 4 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5, hneg6⟩
  simp [c87, hneg, hneg2, hneg3, hneg4, hneg5, hneg6, h2]

theorem c87_r6 {t k o : Int} (ht : 4 ≤ t) (h1 : 6 * t - 1 ≤ o) (h2 : o ≤ m87 t + 1 + 6 * t) : c87 t k o = -(8) * o + 8 * m87 t - 2 + 6 * a87 t := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hnegall : (¬ o ≤ m87 t + 1) ∧ (¬ o ≤ t - 1) ∧ (¬ o ≤ m87 t + 1 + t) ∧ (¬ o ≤ m87 t + 1 + 2 * t) ∧ (¬ o ≤ m87 t + 1 + 3 * t) ∧ (¬ o ≤ m87 t + 1 + 4 * t) ∧ (¬ o ≤ m87 t + 1 + 5 * t) := by omega
  rcases hnegall with ⟨hneg, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7⟩
  simp [c87, hneg, hneg2, hneg3, hneg4, hneg5, hneg6, hneg7, h2]

/-! ## 3. The reachable-state predicate `pred87` (modulo-free offset classes) -/

/-- The reachable states per heading at the top layer `m = m87 t` (`t >= 4`),
enumerated as 64 atomic offset classes `(heading, band, offset run)`.  The
offset is written inline as `L - k*(7*t-1)` so every class fact is a pure
linear omega goal. -/
def pred87 (t L : Int) : Direction → Prop
| .east =>
  (k87 t L = 1 ∧ t ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + t ∧ (L - 1 * (7 * t - 1) + t) % 2 = 0)
      ∨ (k87 t L = 1 ∧ 2 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 2 * t ∧ (L - 1 * (7 * t - 1) + 2 * t) % 2 = 0)
      ∨ (k87 t L = 1 ∧ 3 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 3 * t ∧ (L - 1 * (7 * t - 1) + 3 * t) % 2 = 0)
      ∨ (k87 t L = 1 ∧ 4 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 4 * t ∧ (L - 1 * (7 * t - 1) + 4 * t) % 2 = 0)
      ∨ (k87 t L = 1 ∧ 5 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 5 * t ∧ (L - 1 * (7 * t - 1) + 5 * t) % 2 = 0)
      ∨ (k87 t L = 1 ∧ 6 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 6 * t ∧ (L - 1 * (7 * t - 1) + 6 * t) % 2 = 0)
      ∨ (k87 t L = 2 ∧ 0 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 ∧ (L - 2 * (7 * t - 1)) % 2 = 1)
      ∨ (k87 t L = 2 ∧ t ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + t ∧ (L - 2 * (7 * t - 1) + t) % 2 = 1)
      ∨ (k87 t L = 2 ∧ 2 * t - 1 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + 2 * t ∧ (L - 2 * (7 * t - 1) + 2 * t) % 2 = 1)
      ∨ (k87 t L = 2 ∧ 3 * t - 1 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + 3 * t ∧ (L - 2 * (7 * t - 1) + 3 * t) % 2 = 1)
      ∨ (k87 t L = 2 ∧ 4 * t - 1 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + 4 * t ∧ (L - 2 * (7 * t - 1) + 4 * t) % 2 = 1)
      ∨ (k87 t L = 2 ∧ 5 * t - 1 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + 5 * t ∧ (L - 2 * (7 * t - 1) + 5 * t) % 2 = 1)
      ∨ (k87 t L = 2 ∧ 6 * t - 1 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + 6 * t ∧ (L - 2 * (7 * t - 1) + 6 * t) % 2 = 1)
      ∨ (k87 t L = 3 ∧ 0 ≤ L - 3 * (7 * t - 1) ∧ L - 3 * (7 * t - 1) ≤ m87 t + 2 ∧ (L - 3 * (7 * t - 1)) % 2 = 0)
      ∨ (k87 t L = 3 ∧ t ≤ L - 3 * (7 * t - 1) ∧ L - 3 * (7 * t - 1) ≤ t + m87 t ∧ (L - 3 * (7 * t - 1) + t) % 2 = 0)
  | .north =>
  (k87 t L = 1 ∧ 0 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 ∧ (L - 1 * (7 * t - 1)) % 2 = 1)
      ∨ (k87 t L = 1 ∧ L - 1 * (7 * t - 1) = t - 1)
      ∨ (k87 t L = 1 ∧ t ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + t ∧ (L - 1 * (7 * t - 1) + t) % 2 = 1)
      ∨ (k87 t L = 1 ∧ 2 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 2 * t ∧ (L - 1 * (7 * t - 1) + 2 * t) % 2 = 1)
      ∨ (k87 t L = 1 ∧ 3 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 3 * t ∧ (L - 1 * (7 * t - 1) + 3 * t) % 2 = 1)
      ∨ (k87 t L = 1 ∧ 4 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 4 * t ∧ (L - 1 * (7 * t - 1) + 4 * t) % 2 = 1)
      ∨ (k87 t L = 1 ∧ 5 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 5 * t ∧ (L - 1 * (7 * t - 1) + 5 * t) % 2 = 1)
      ∨ (k87 t L = 1 ∧ 6 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 6 * t ∧ (L - 1 * (7 * t - 1) + 6 * t) % 2 = 1)
      ∨ (k87 t L = 2 ∧ 0 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 ∧ (L - 2 * (7 * t - 1)) % 2 = 0)
      ∨ (k87 t L = 2 ∧ t ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + t ∧ (L - 2 * (7 * t - 1) + t) % 2 = 0)
      ∨ (k87 t L = 2 ∧ 2 * t - 1 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + 2 * t ∧ (L - 2 * (7 * t - 1) + 2 * t) % 2 = 0)
      ∨ (k87 t L = 2 ∧ 3 * t - 1 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + 3 * t ∧ (L - 2 * (7 * t - 1) + 3 * t) % 2 = 0)
      ∨ (k87 t L = 2 ∧ 4 * t - 1 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + 4 * t ∧ (L - 2 * (7 * t - 1) + 4 * t) % 2 = 0)
      ∨ (k87 t L = 2 ∧ 5 * t - 1 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + 5 * t ∧ (L - 2 * (7 * t - 1) + 5 * t) % 2 = 0)
      ∨ (k87 t L = 2 ∧ 6 * t - 1 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + 6 * t ∧ (L - 2 * (7 * t - 1) + 6 * t) % 2 = 0)
      ∨ (k87 t L = 3 ∧ 0 ≤ L - 3 * (7 * t - 1) ∧ L - 3 * (7 * t - 1) ≤ m87 t + 1 ∧ (L - 3 * (7 * t - 1)) % 2 = 1)
      ∨ (k87 t L = 3 ∧ t ≤ L - 3 * (7 * t - 1) ∧ L - 3 * (7 * t - 1) ≤ t + m87 t ∧ (L - 3 * (7 * t - 1) + t) % 2 = 1)
  | .west =>
  (k87 t L = 0 ∧ 0 ≤ L ∧ L ≤ m87 t + 1 ∧ (L) % 2 = 1)
      ∨ (k87 t L = 0 ∧ t - 1 ≤ L ∧ L ≤ m87 t + 1 + t ∧ (L + t) % 2 = 1)
      ∨ (k87 t L = 0 ∧ 2 * t - 1 ≤ L ∧ L ≤ m87 t + 1 + 2 * t ∧ (L + 2 * t) % 2 = 1)
      ∨ (k87 t L = 0 ∧ 3 * t - 1 ≤ L ∧ L ≤ m87 t + 1 + 3 * t ∧ (L + 3 * t) % 2 = 1)
      ∨ (k87 t L = 0 ∧ 4 * t - 1 ≤ L ∧ L ≤ m87 t + 1 + 4 * t ∧ (L + 4 * t) % 2 = 1)
      ∨ (k87 t L = 0 ∧ 5 * t - 1 ≤ L ∧ L ≤ m87 t + 1 + 5 * t ∧ (L + 5 * t) % 2 = 1)
      ∨ (k87 t L = 0 ∧ 6 * t - 1 ≤ L ∧ L ≤ m87 t + 1 + 6 * t ∧ (L + 6 * t) % 2 = 1)
      ∨ (k87 t L = 1 ∧ 0 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 ∧ (L - 1 * (7 * t - 1)) % 2 = 0)
      ∨ (k87 t L = 1 ∧ t ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + t ∧ (L - 1 * (7 * t - 1) + t) % 2 = 0)
      ∨ (k87 t L = 1 ∧ 2 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 2 * t ∧ (L - 1 * (7 * t - 1) + 2 * t) % 2 = 0)
      ∨ (k87 t L = 1 ∧ 3 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 3 * t ∧ (L - 1 * (7 * t - 1) + 3 * t) % 2 = 0)
      ∨ (k87 t L = 1 ∧ 4 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 4 * t ∧ (L - 1 * (7 * t - 1) + 4 * t) % 2 = 0)
      ∨ (k87 t L = 1 ∧ 5 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 5 * t ∧ (L - 1 * (7 * t - 1) + 5 * t) % 2 = 0)
      ∨ (k87 t L = 1 ∧ 6 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 6 * t ∧ (L - 1 * (7 * t - 1) + 6 * t) % 2 = 0)
      ∨ (k87 t L = 2 ∧ 0 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t - 1 ∧ (L - 2 * (7 * t - 1)) % 2 = 1)
  | .south =>
  (k87 t L = 0 ∧ 0 ≤ L ∧ L ≤ m87 t + 1 ∧ (L) % 2 = 0)
      ∨ (k87 t L = 0 ∧ t - 1 ≤ L ∧ L ≤ m87 t + 1 + t ∧ (L + t) % 2 = 0)
      ∨ (k87 t L = 0 ∧ 2 * t - 1 ≤ L ∧ L ≤ m87 t + 1 + 2 * t ∧ (L + 2 * t) % 2 = 0)
      ∨ (k87 t L = 0 ∧ 3 * t - 1 ≤ L ∧ L ≤ m87 t + 1 + 3 * t ∧ (L + 3 * t) % 2 = 0)
      ∨ (k87 t L = 0 ∧ 4 * t - 1 ≤ L ∧ L ≤ m87 t + 1 + 4 * t ∧ (L + 4 * t) % 2 = 0)
      ∨ (k87 t L = 0 ∧ 5 * t - 1 ≤ L ∧ L ≤ m87 t + 1 + 5 * t ∧ (L + 5 * t) % 2 = 0)
      ∨ (k87 t L = 0 ∧ 6 * t - 1 ≤ L ∧ L ≤ m87 t + 1 + 6 * t ∧ (L + 6 * t) % 2 = 0)
      ∨ (k87 t L = 1 ∧ 0 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 ∧ (L - 1 * (7 * t - 1)) % 2 = 1)
      ∨ (k87 t L = 1 ∧ t ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + t ∧ (L - 1 * (7 * t - 1) + t) % 2 = 1)
      ∨ (k87 t L = 1 ∧ 2 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 2 * t ∧ (L - 1 * (7 * t - 1) + 2 * t) % 2 = 1)
      ∨ (k87 t L = 1 ∧ 3 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 3 * t ∧ (L - 1 * (7 * t - 1) + 3 * t) % 2 = 1)
      ∨ (k87 t L = 1 ∧ 4 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 4 * t ∧ (L - 1 * (7 * t - 1) + 4 * t) % 2 = 1)
      ∨ (k87 t L = 1 ∧ 5 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 5 * t ∧ (L - 1 * (7 * t - 1) + 5 * t) % 2 = 1)
      ∨ (k87 t L = 1 ∧ 6 * t - 1 ≤ L - 1 * (7 * t - 1) ∧ L - 1 * (7 * t - 1) ≤ m87 t + 1 + 6 * t ∧ (L - 1 * (7 * t - 1) + 6 * t) % 2 = 1)
      ∨ (k87 t L = 2 ∧ 0 ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 ∧ (L - 2 * (7 * t - 1)) % 2 = 0)
      ∨ (k87 t L = 2 ∧ L - 2 * (7 * t - 1) = m87 t + 2)
      ∨ (k87 t L = 2 ∧ t ≤ L - 2 * (7 * t - 1) ∧ L - 2 * (7 * t - 1) ≤ m87 t + 1 + t ∧ (L - 2 * (7 * t - 1) + t) % 2 = 0)
/-! ## 4. The 64 class lemmas `fam16_case_<i>` -/

/-- Each `fam16_case_<i>` is a standalone pure-linear fact: the legal
successor of a state in that class is again in `pred87`, and the potential
`phi87` advances by exactly the unit displacement of the new heading.  Bodies
only reference the `X87_*` / `c87_*` reduction lemmas. -/

theorem fam16_case_E_b1_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : t ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + t) (h3 : (L - 1 * (7 * t - 1) + t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 + t := by omega
      have h3' : (L + -(7 * t - 1) + t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r1lo (t := t) (k := 0) (o := L + -(7 * t - 1)) ht (by omega) h1' h2',
            c87_r1lo (t := t) (k := 0) (o := L + -(7 * t - 1)) ht (by omega) h1' h2',
            X87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + t := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1) + t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r1 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r1 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_E_b1_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 2 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 2 * t) (h3 : (L - 1 * (7 * t - 1) + 2 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + -(7 * t - 1) + 2 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r2 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            X87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1) + 2 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r2 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_E_b1_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 3 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 3 * t) (h3 : (L - 1 * (7 * t - 1) + 3 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 + 3 * t := by omega
      have h3' : (L + -(7 * t - 1) + 3 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r3 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            c87_r3 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            X87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 3 * t := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1) + 3 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r3 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r3 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_E_b1_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 4 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 4 * t) (h3 : (L - 1 * (7 * t - 1) + 4 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 + 4 * t := by omega
      have h3' : (L + -(7 * t - 1) + 4 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r4 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            c87_r4 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            X87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 4 * t := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1) + 4 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r4 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r4 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_E_b1_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 5 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 5 * t) (h3 : (L - 1 * (7 * t - 1) + 5 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 + 5 * t := by omega
      have h3' : (L + -(7 * t - 1) + 5 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r5 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            c87_r5 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            X87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 5 * t := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1) + 5 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r5 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r5 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_E_b1_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 6 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 6 * t) (h3 : (L - 1 * (7 * t - 1) + 6 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + -(7 * t - 1) + 6 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r6 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            X87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1) + 6 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r6 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_E_b2_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 0 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1) (h3 : (L - 2 * (7 * t - 1)) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 := by omega
      have h3' : (L + -(7 * t - 1) - 1 * (7 * t - 1)) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_le (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h2',
            c87_le (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h2',
            X87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
            c87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 3 := k87_r3 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + (7 * t - 1) - 3 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 3 * (7 * t - 1) ≤ m87 t + 1 := by omega
      have h3' : (L + (7 * t - 1) - 3 * (7 * t - 1)) % 2 = 1 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 3 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .east) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 3) (o := L + (7 * t - 1) - 3 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_le (t := t) (k := 3) (o := L + (7 * t - 1) - 3 * (7 * t - 1)) ht h2',
            c87_le (t := t) (k := 3) (o := L + (7 * t - 1) - 3 * (7 * t - 1)) ht h2',
            X87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
            c87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_E_b2_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : t ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + t) (h3 : (L - 2 * (7 * t - 1) + t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + t := by omega
      have h3' : (L + -(7 * t - 1) - 1 * (7 * t - 1) + t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r1 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r1 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r1 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r1 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      by_cases hle : (L - 2 * (7 * t - 1)) ≤ m87 t + t
      · 
        clear hleg
        have hk' : k87 t (L + (7 * t - 1)) = 3 := k87_r3 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega)
        have h1' : t ≤ (L + (7 * t - 1) - 3 * (7 * t - 1)) := by omega
        have h2' : (L + (7 * t - 1) - 3 * (7 * t - 1)) ≤ t + m87 t := by omega
        have h3' : ((L + (7 * t - 1) - 3 * (7 * t - 1)) + t) % 2 = 1 := by omega
        have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))))))
        have ho : o87 t L = (L - 2 * (7 * t - 1)) := by simp [o87, hk, b87]
        have ho' : o87 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 3 * (7 * t - 1)) := by simp [o87, hk', b87]
        have hu : u34 (turn true .east) = (0, 1) := rfl
        exact ⟨hcl, by
          rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 3) (o := (L + (7 * t - 1) - 3 * (7 * t - 1))) hk' ho',
              phi87_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (7 * t - 1))) hk ho]
          rw [X87_r1 (t := t) (k := 3) (o := (L + (7 * t - 1) - 3 * (7 * t - 1))) ht h1' (by omega),
              c87_r1 (t := t) (k := 3) (o := (L + (7 * t - 1) - 3 * (7 * t - 1))) ht h1' (by omega),
              X87_r1 (t := t) (k := 2) (o := (L - 2 * (7 * t - 1))) ht h1 h2,
              c87_r1 (t := t) (k := 2) (o := (L - 2 * (7 * t - 1))) ht h1 h2,
              hu]
          clear hk hk' ho ho' hu h1 h1' h2 h3 h2' h3' hmle hmge hme ze hcl
          simp only [b87, a87, addPoint]
          apply Prod.ext <;> omega⟩
      · exfalso
        omega

theorem fam16_case_E_b2_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 2 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + 2 * t) (h3 : (L - 2 * (7 * t - 1) + 2 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + -(7 * t - 1) - 1 * (7 * t - 1) + 2 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r2 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r2 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r2 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_E_b2_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 3 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + 3 * t) (h3 : (L - 2 * (7 * t - 1) + 3 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 3 * t := by omega
      have h3' : (L + -(7 * t - 1) - 1 * (7 * t - 1) + 3 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r3 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r3 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r3 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r3 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_E_b2_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 4 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + 4 * t) (h3 : (L - 2 * (7 * t - 1) + 4 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 4 * t := by omega
      have h3' : (L + -(7 * t - 1) - 1 * (7 * t - 1) + 4 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r4 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r4 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r4 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r4 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_E_b2_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 5 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + 5 * t) (h3 : (L - 2 * (7 * t - 1) + 5 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 5 * t := by omega
      have h3' : (L + -(7 * t - 1) - 1 * (7 * t - 1) + 5 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r5 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r5 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r5 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r5 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_E_b2_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 6 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + 6 * t) (h3 : (L - 2 * (7 * t - 1) + 6 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + -(7 * t - 1) - 1 * (7 * t - 1) + 6 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r6 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r6 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r6 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_E_b3_A_m2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 3) (h1 : 0 ≤ L - 3 * (7 * t - 1)) (h2 : L - 3 * (7 * t - 1) ≤ m87 t + 2) (h3 : (L - 3 * (7 * t - 1)) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      by_cases hle : (L - 3 * (7 * t - 1)) ≤ m87 t + 1
      · 
        clear hleg
        have hk' : k87 t (L + -(7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
        have h1' : 0 ≤ (L + -(7 * t - 1) - 2 * (7 * t - 1)) := by omega
        have h2' : (L + -(7 * t - 1) - 2 * (7 * t - 1)) ≤ m87 t + 1 := by omega
        have h3' : ((L + -(7 * t - 1) - 2 * (7 * t - 1))) % 2 = 0 := by omega
        have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))))
        have ho : o87 t L = (L - 3 * (7 * t - 1)) := by simp [o87, hk, b87]
        have ho' : o87 t (L + -(7 * t - 1)) = (L + -(7 * t - 1) - 2 * (7 * t - 1)) := by simp [o87, hk', b87]
        have hu : u34 (turn false .east) = (0, -1) := rfl
        exact ⟨hcl, by
          rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 2) (o := (L + -(7 * t - 1) - 2 * (7 * t - 1))) hk' ho',
              phi87_reduce (t := t) (L := L) (k := 3) (o := (L - 3 * (7 * t - 1))) hk ho]
          rw [X87_le (t := t) (k := 2) (o := (L + -(7 * t - 1) - 2 * (7 * t - 1))) ht h2',
              c87_le (t := t) (k := 2) (o := (L + -(7 * t - 1) - 2 * (7 * t - 1))) ht h2',
              X87_r0hi (t := t) (k := 3) (o := (L - 3 * (7 * t - 1))) ht (by omega) h2,
              c87_r0hi (t := t) (k := 3) (o := (L - 3 * (7 * t - 1))) ht (by omega) h2,
              hu]
          clear hk hk' ho ho' hu h1 h1' h2 h3 h2' h3' hmle hmge hme ze hcl
          simp only [b87, a87, addPoint]
          apply Prod.ext <;> omega⟩
      · 
        clear hleg
        have hk' : k87 t (L + -(7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
        have h1' : (L + -(7 * t - 1) - 2 * (7 * t - 1)) = m87 t + 2 := by omega
        have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' h1'))))))))))))))))
        have ho : o87 t L = (L - 3 * (7 * t - 1)) := by simp [o87, hk, b87]
        have ho' : o87 t (L + -(7 * t - 1)) = (L + -(7 * t - 1) - 2 * (7 * t - 1)) := by simp [o87, hk', b87]
        have hu : u34 (turn false .east) = (0, -1) := rfl
        exact ⟨hcl, by
          rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 2) (o := (L + -(7 * t - 1) - 2 * (7 * t - 1))) hk' ho',
              phi87_reduce (t := t) (L := L) (k := 3) (o := (L - 3 * (7 * t - 1))) hk ho]
          rw [X87_r0hi (t := t) (k := 2) (o := (L + -(7 * t - 1) - 2 * (7 * t - 1))) ht (by omega) (by omega),
              c87_r0hi (t := t) (k := 2) (o := (L + -(7 * t - 1) - 2 * (7 * t - 1))) ht (by omega) (by omega),
              X87_r0hi (t := t) (k := 3) (o := (L - 3 * (7 * t - 1))) ht (by omega) h2,
              c87_r0hi (t := t) (k := 3) (o := (L - 3 * (7 * t - 1))) ht (by omega) h2,
              hu]
          clear hk hk' ho ho' hu h1 h1' h2 h3 hmle hmge hme ze hcl
          simp only [b87, a87, addPoint]
          apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_E_b3_B {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 3) (h1 : t ≤ L - 3 * (7 * t - 1)) (h2 : L - 3 * (7 * t - 1) ≤ t + m87 t) (h3 : (L - 3 * (7 * t - 1) + t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .east) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .east) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 (succPQ (a87 t) (b87 t) (L, .east) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .east) c).1 =
        addPoint (phi87 t L) (u34 (turn c .east)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) false = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + -(7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + t := by omega
      have h3' : (L + -(7 * t - 1) - 2 * (7 * t - 1) + t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))))))
      have ho : o87 t L = L - 3 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .east) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 2) (o := L + -(7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 3) (o := L - 3 * (7 * t - 1)) hk ho]
        rw [X87_r1 (t := t) (k := 2) (o := L + -(7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r1 (t := t) (k := 2) (o := L + -(7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r1 (t := t) (k := 3) (o := L - 3 * (7 * t - 1)) ht h1 (by omega),
            c87_r1 (t := t) (k := 3) (o := L - 3 * (7 * t - 1)) ht h1 (by omega),
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .east) true = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_N_b1_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 0 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1) (h3 : (L - 1 * (7 * t - 1)) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r1 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r1 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
            c87_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_N_b1_tm1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : L - 1 * (7 * t - 1) = t - 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + 2 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r2 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r1lo (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht (by omega) (by omega) (by omega),
            c87_r1lo (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht (by omega) (by omega) (by omega),
            hu]
        clear hk hk' ho ho' hu h1 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_N_b1_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : t ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + t) (h3 : (L - 1 * (7 * t - 1) + t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + 2 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r2 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 := by omega
      have h3' : (L + -(8 * t - 1)) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_le (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h2',
            c87_le (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h2',
            X87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b1_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 2 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 2 * t) (h3 : (L - 1 * (7 * t - 1) + 2 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 3 * t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + 3 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r3 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r3 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + t := by omega
      have h3' : (L + -(8 * t - 1) + t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r1lo (t := t) (k := 0) (o := L + -(8 * t - 1)) ht (by omega) h1' h2',
            c87_r1lo (t := t) (k := 0) (o := L + -(8 * t - 1)) ht (by omega) h1' h2',
            X87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b1_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 3 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 3 * t) (h3 : (L - 1 * (7 * t - 1) + 3 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 4 * t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + 4 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r4 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r4 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + -(8 * t - 1) + 2 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r2 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            X87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b1_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 4 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 4 * t) (h3 : (L - 1 * (7 * t - 1) + 4 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 5 * t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + 5 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r5 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r5 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + 3 * t := by omega
      have h3' : (L + -(8 * t - 1) + 3 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r3 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            c87_r3 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            X87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b1_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 5 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 5 * t) (h3 : (L - 1 * (7 * t - 1) + 5 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + 6 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r6 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + 4 * t := by omega
      have h3' : (L + -(8 * t - 1) + 4 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r4 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            c87_r4 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            X87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b1_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 6 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 6 * t) (h3 : (L - 1 * (7 * t - 1) + 6 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 3 := k87_r3 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + (8 * t - 1) - 3 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 3 * (7 * t - 1) ≤ m87 t + 2 := by omega
      have h3' : (L + (8 * t - 1) - 3 * (7 * t - 1)) % 2 = 0 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 3 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r0hi (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht (by omega) h2',
            c87_r0hi (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht (by omega) h2',
            X87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + 5 * t := by omega
      have h3' : (L + -(8 * t - 1) + 5 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r5 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            c87_r5 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            X87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b2_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 0 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1) (h3 : (L - 2 * (7 * t - 1)) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 3 := k87_r3 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega)
      have h1' : t ≤ L + (8 * t - 1) - 3 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 3 * (7 * t - 1) ≤ t + m87 t := by omega
      have h3' : (L + (8 * t - 1) - 3 * (7 * t - 1) + t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 3 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .north) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r1 (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht h1' (by omega),
            c87_r1 (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht h1' (by omega),
            X87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
            c87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + -(8 * t - 1) + 6 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r6 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            X87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
            c87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b2_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : t ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + t) (h3 : (L - 2 * (7 * t - 1) + t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 := by omega
      have h3' : (L + -(8 * t - 1) - 1 * (7 * t - 1)) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_le (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h2',
            c87_le (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h2',
            X87_r1 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r1 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b2_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 2 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + 2 * t) (h3 : (L - 2 * (7 * t - 1) + 2 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + t := by omega
      have h3' : (L + -(8 * t - 1) - 1 * (7 * t - 1) + t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r1 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r1 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r2 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r2 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b2_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 3 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + 3 * t) (h3 : (L - 2 * (7 * t - 1) + 3 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + -(8 * t - 1) - 1 * (7 * t - 1) + 2 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r2 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r3 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r3 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b2_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 4 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + 4 * t) (h3 : (L - 2 * (7 * t - 1) + 4 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 3 * t := by omega
      have h3' : (L + -(8 * t - 1) - 1 * (7 * t - 1) + 3 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r3 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r3 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r4 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r4 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b2_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 5 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + 5 * t) (h3 : (L - 2 * (7 * t - 1) + 5 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 4 * t := by omega
      have h3' : (L + -(8 * t - 1) - 1 * (7 * t - 1) + 4 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r4 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r4 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r5 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r5 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b2_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 6 * t - 1 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + 6 * t) (h3 : (L - 2 * (7 * t - 1) + 6 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 5 * t := by omega
      have h3' : (L + -(8 * t - 1) - 1 * (7 * t - 1) + 5 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r5 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r5 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r6 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r6 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b3_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 3) (h1 : 0 ≤ L - 3 * (7 * t - 1)) (h2 : L - 3 * (7 * t - 1) ≤ m87 t + 1) (h3 : (L - 3 * (7 * t - 1)) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + -(8 * t - 1) - 1 * (7 * t - 1) + 6 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))))
      have ho : o87 t L = L - 3 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 3) (o := L - 3 * (7 * t - 1)) hk ho]
        rw [X87_r6 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_le (t := t) (k := 3) (o := L - 3 * (7 * t - 1)) ht h2,
            c87_le (t := t) (k := 3) (o := L - 3 * (7 * t - 1)) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_N_b3_B {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 3) (h1 : t ≤ L - 3 * (7 * t - 1)) (h2 : L - 3 * (7 * t - 1) ≤ t + m87 t) (h3 : (L - 3 * (7 * t - 1) + t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .north) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .north) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 (succPQ (a87 t) (b87 t) (L, .north) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .north) c).1 =
        addPoint (phi87 t L) (u34 (turn c .north)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) false = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .north) true = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + -(8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t - 1 := by omega
      have h3' : (L + -(8 * t - 1) - 2 * (7 * t - 1)) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))))
      have ho : o87 t L = L - 3 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .north) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 2) (o := L + -(8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 3) (o := L - 3 * (7 * t - 1)) hk ho]
        rw [X87_le (t := t) (k := 2) (o := L + -(8 * t - 1) - 2 * (7 * t - 1)) ht (by omega),
            c87_le (t := t) (k := 2) (o := L + -(8 * t - 1) - 2 * (7 * t - 1)) ht (by omega),
            X87_r1 (t := t) (k := 3) (o := L - 3 * (7 * t - 1)) ht h1 (by omega),
            c87_r1 (t := t) (k := 3) (o := L - 3 * (7 * t - 1)) ht h1 (by omega),
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_W_b0_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : 0 ≤ L) (h2 : L ≤ m87 t + 1) (h3 : (L) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + (7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 := by omega
      have h3' : (L + (7 * t - 1) - 1 * (7 * t - 1)) % 2 = 1 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_le (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h2',
            c87_le (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h2',
            X87_le (t := t) (k := 0) (o := L) ht h2,
            c87_le (t := t) (k := 0) (o := L) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_W_b0_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : t - 1 ≤ L) (h2 : L ≤ m87 t + 1 + t) (h3 : (L + t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      by_cases hle : L ≤ t - 1
      · 
        clear hleg
        have hk' : k87 t (L + (7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
        have h1' : (L + (7 * t - 1) - 1 * (7 * t - 1)) = t - 1 := by omega
        have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inl (And.intro hk' h1'))
        have ho : o87 t L = L := by simp [o87, hk, b87]
        have ho' : o87 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 1 * (7 * t - 1)) := by simp [o87, hk', b87]
        have hu : u34 (turn false .west) = (0, 1) := rfl
        exact ⟨hcl, by
          rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := (L + (7 * t - 1) - 1 * (7 * t - 1))) hk' ho',
              phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
          rw [X87_r1lo (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (7 * t - 1))) ht (by omega) (by omega) (by omega),
              c87_r1lo (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (7 * t - 1))) ht (by omega) (by omega) (by omega),
              X87_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2,
              c87_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2,
              hu]
          clear hk hk' ho ho' hu h1 h2 h3 h1' hmle hmge hme ze hcl
          simp only [b87, a87, addPoint]
          apply Prod.ext <;> omega⟩
      · 
        clear hleg
        have hk' : k87 t (L + (7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
        have h1' : t ≤ (L + (7 * t - 1) - 1 * (7 * t - 1)) := by omega
        have h2' : (L + (7 * t - 1) - 1 * (7 * t - 1)) ≤ m87 t + 1 + t := by omega
        have h3' : ((L + (7 * t - 1) - 1 * (7 * t - 1)) + t) % 2 = 1 := by omega
        have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))
        have ho : o87 t L = L := by simp [o87, hk, b87]
        have ho' : o87 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 1 * (7 * t - 1)) := by simp [o87, hk', b87]
        have hu : u34 (turn false .west) = (0, 1) := rfl
        exact ⟨hcl, by
          rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := (L + (7 * t - 1) - 1 * (7 * t - 1))) hk' ho',
              phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
          rw [X87_r1 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (7 * t - 1))) ht h1' h2',
              c87_r1 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (7 * t - 1))) ht h1' h2',
              X87_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2,
              c87_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2,
              hu]
          clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
          simp only [b87, a87, addPoint]
          apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_W_b0_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : 2 * t - 1 ≤ L) (h2 : L ≤ m87 t + 1 + 2 * t) (h3 : (L + 2 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + (7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + (7 * t - 1) - 1 * (7 * t - 1) + 2 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_r2 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r2 (t := t) (k := 0) (o := L) ht h1 h2,
            c87_r2 (t := t) (k := 0) (o := L) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_W_b0_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : 3 * t - 1 ≤ L) (h2 : L ≤ m87 t + 1 + 3 * t) (h3 : (L + 3 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + (7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 3 * t := by omega
      have h3' : (L + (7 * t - 1) - 1 * (7 * t - 1) + 3 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_r3 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r3 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r3 (t := t) (k := 0) (o := L) ht h1 h2,
            c87_r3 (t := t) (k := 0) (o := L) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_W_b0_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : 4 * t - 1 ≤ L) (h2 : L ≤ m87 t + 1 + 4 * t) (h3 : (L + 4 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + (7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 4 * t := by omega
      have h3' : (L + (7 * t - 1) - 1 * (7 * t - 1) + 4 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_r4 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r4 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r4 (t := t) (k := 0) (o := L) ht h1 h2,
            c87_r4 (t := t) (k := 0) (o := L) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_W_b0_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : 5 * t - 1 ≤ L) (h2 : L ≤ m87 t + 1 + 5 * t) (h3 : (L + 5 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + (7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 5 * t := by omega
      have h3' : (L + (7 * t - 1) - 1 * (7 * t - 1) + 5 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_r5 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r5 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r5 (t := t) (k := 0) (o := L) ht h1 h2,
            c87_r5 (t := t) (k := 0) (o := L) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_W_b0_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : 6 * t - 1 ≤ L) (h2 : L ≤ m87 t + 1 + 6 * t) (h3 : (L + 6 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + (7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + (7 * t - 1) - 1 * (7 * t - 1) + 6 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_r6 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 1) (o := L + (7 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r6 (t := t) (k := 0) (o := L) ht h1 h2,
            c87_r6 (t := t) (k := 0) (o := L) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_W_b1_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 0 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1) (h3 : (L - 1 * (7 * t - 1)) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1)) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_le (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h2',
            c87_le (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h2',
            X87_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
            c87_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 := by omega
      have h3' : (L + -(7 * t - 1)) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_le (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h2',
            c87_le (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h2',
            X87_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
            c87_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_W_b1_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : t ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + t) (h3 : (L - 1 * (7 * t - 1) + t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + t := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1) + t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r1 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r1 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 + t := by omega
      have h3' : (L + -(7 * t - 1) + t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r1lo (t := t) (k := 0) (o := L + -(7 * t - 1)) ht (by omega) h1' h2',
            c87_r1lo (t := t) (k := 0) (o := L + -(7 * t - 1)) ht (by omega) h1' h2',
            X87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_W_b1_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 2 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 2 * t) (h3 : (L - 1 * (7 * t - 1) + 2 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1) + 2 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r2 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + -(7 * t - 1) + 2 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r2 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            X87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_W_b1_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 3 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 3 * t) (h3 : (L - 1 * (7 * t - 1) + 3 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 3 * t := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1) + 3 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r3 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r3 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 + 3 * t := by omega
      have h3' : (L + -(7 * t - 1) + 3 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r3 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            c87_r3 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            X87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_W_b1_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 4 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 4 * t) (h3 : (L - 1 * (7 * t - 1) + 4 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 4 * t := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1) + 4 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r4 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r4 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 + 4 * t := by omega
      have h3' : (L + -(7 * t - 1) + 4 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r4 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            c87_r4 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            X87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_W_b1_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 5 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 5 * t) (h3 : (L - 1 * (7 * t - 1) + 5 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 5 * t := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1) + 5 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r5 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r5 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 + 5 * t := by omega
      have h3' : (L + -(7 * t - 1) + 5 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r5 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            c87_r5 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            X87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_W_b1_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 6 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 6 * t) (h3 : (L - 1 * (7 * t - 1) + 6 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + (7 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + (7 * t - 1) - 2 * (7 * t - 1) + 6 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r6 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 2) (o := L + (7 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + -(7 * t - 1) + 6 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := L + -(7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r6 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 0) (o := L + -(7 * t - 1)) ht h1' h2',
            X87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_W_b2_A_mm1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 0 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t - 1) (h3 : (L - 2 * (7 * t - 1)) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .west) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .west) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 (succPQ (a87 t) (b87 t) (L, .west) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .west) c).1 =
        addPoint (phi87 t L) (u34 (turn c .west)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) false = (L + (7 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (7 * t - 1)) = 3 := k87_r3 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + (7 * t - 1) - 3 * (7 * t - 1) := by omega
      have h2' : L + (7 * t - 1) - 3 * (7 * t - 1) ≤ m87 t + 1 := by omega
      have h3' : (L + (7 * t - 1) - 3 * (7 * t - 1)) % 2 = 1 := by omega
      have hcl : pred87 t (L + (7 * t - 1)) .north := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (7 * t - 1)) = L + (7 * t - 1) - 3 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .west) = (0, 1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (7 * t - 1)) (k := 3) (o := L + (7 * t - 1) - 3 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_le (t := t) (k := 3) (o := L + (7 * t - 1) - 3 * (7 * t - 1)) ht h2',
            c87_le (t := t) (k := 3) (o := L + (7 * t - 1) - 3 * (7 * t - 1)) ht h2',
            X87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht (by omega),
            c87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht (by omega),
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .west) true = (L + -(7 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(7 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + -(7 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(7 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 := by omega
      have h3' : (L + -(7 * t - 1) - 1 * (7 * t - 1)) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(7 * t - 1)) .south := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(7 * t - 1)) = L + -(7 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .west) = (0, -1) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_le (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h2',
            c87_le (t := t) (k := 1) (o := L + -(7 * t - 1) - 1 * (7 * t - 1)) ht h2',
            X87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht (by omega),
            c87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht (by omega),
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b0_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : 0 ≤ L) (h2 : L ≤ m87 t + 1) (h3 : (L) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + (8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + t := by omega
      have h3' : (L + (8 * t - 1) - 1 * (7 * t - 1) + t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_r1 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r1 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_le (t := t) (k := 0) (o := L) ht h2,
            c87_le (t := t) (k := 0) (o := L) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b0_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : t - 1 ≤ L) (h2 : L ≤ m87 t + 1 + t) (h3 : (L + t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + (8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + (8 * t - 1) - 1 * (7 * t - 1) + 2 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_r2 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2,
            c87_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b0_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : 2 * t - 1 ≤ L) (h2 : L ≤ m87 t + 1 + 2 * t) (h3 : (L + 2 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + (8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 3 * t := by omega
      have h3' : (L + (8 * t - 1) - 1 * (7 * t - 1) + 3 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_r3 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r3 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r2 (t := t) (k := 0) (o := L) ht h1 h2,
            c87_r2 (t := t) (k := 0) (o := L) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b0_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : 3 * t - 1 ≤ L) (h2 : L ≤ m87 t + 1 + 3 * t) (h3 : (L + 3 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + (8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 4 * t := by omega
      have h3' : (L + (8 * t - 1) - 1 * (7 * t - 1) + 4 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_r4 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r4 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r3 (t := t) (k := 0) (o := L) ht h1 h2,
            c87_r3 (t := t) (k := 0) (o := L) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b0_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : 4 * t - 1 ≤ L) (h2 : L ≤ m87 t + 1 + 4 * t) (h3 : (L + 4 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + (8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 5 * t := by omega
      have h3' : (L + (8 * t - 1) - 1 * (7 * t - 1) + 5 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_r5 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r5 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r4 (t := t) (k := 0) (o := L) ht h1 h2,
            c87_r4 (t := t) (k := 0) (o := L) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b0_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : 5 * t - 1 ≤ L) (h2 : L ≤ m87 t + 1 + 5 * t) (h3 : (L + 5 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + (8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + (8 * t - 1) - 1 * (7 * t - 1) + 6 * t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_r6 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 1) (o := L + (8 * t - 1) - 1 * (7 * t - 1)) ht h1' h2',
            X87_r5 (t := t) (k := 0) (o := L) ht h1 h2,
            c87_r5 (t := t) (k := 0) (o := L) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b0_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 0) (h1 : 6 * t - 1 ≤ L) (h2 : L ≤ m87 t + 1 + 6 * t) (h3 : (L + 6 * t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1)) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      have ho : o87 t L = L := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 0) (o := L) hk ho]
        rw [X87_le (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h2',
            c87_le (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h2',
            X87_r6 (t := t) (k := 0) (o := L) ht h1 h2,
            c87_r6 (t := t) (k := 0) (o := L) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b1_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 0 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1) (h3 : (L - 1 * (7 * t - 1)) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r1 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r1 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
            c87_le (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b1_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : t ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + t) (h3 : (L - 1 * (7 * t - 1) + t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 := by omega
      have h3' : (L + -(8 * t - 1)) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_le (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h2',
            c87_le (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h2',
            X87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + 2 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r2 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r1 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b1_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 2 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 2 * t) (h3 : (L - 1 * (7 * t - 1) + 2 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + t := by omega
      have h3' : (L + -(8 * t - 1) + t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r1lo (t := t) (k := 0) (o := L + -(8 * t - 1)) ht (by omega) h1' h2',
            c87_r1lo (t := t) (k := 0) (o := L + -(8 * t - 1)) ht (by omega) h1' h2',
            X87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 3 * t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + 3 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r3 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r3 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r2 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b1_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 3 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 3 * t) (h3 : (L - 1 * (7 * t - 1) + 3 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + 2 * t := by omega
      have h3' : (L + -(8 * t - 1) + 2 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r2 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            c87_r2 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            X87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 4 * t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + 4 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r4 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r4 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r3 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b1_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 4 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 4 * t) (h3 : (L - 1 * (7 * t - 1) + 4 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + 3 * t := by omega
      have h3' : (L + -(8 * t - 1) + 3 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r3 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            c87_r3 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            X87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 5 * t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + 5 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r5 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r5 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r4 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b1_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 5 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 5 * t) (h3 : (L - 1 * (7 * t - 1) + 5 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + 4 * t := by omega
      have h3' : (L + -(8 * t - 1) + 4 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r4 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            c87_r4 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            X87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 2 := k87_r2 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + (8 * t - 1) - 2 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 2 * (7 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + (8 * t - 1) - 2 * (7 * t - 1) + 6 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 2 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r6 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 2) (o := L + (8 * t - 1) - 2 * (7 * t - 1)) ht h1' h2',
            X87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r5 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b1_r6 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 1) (h1 : 6 * t - 1 ≤ L - 1 * (7 * t - 1)) (h2 : L - 1 * (7 * t - 1) ≤ m87 t + 1 + 6 * t) (h3 : (L - 1 * (7 * t - 1) + 6 * t) % 2 = 1) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + 5 * t := by omega
      have h3' : (L + -(8 * t - 1) + 5 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r5 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            c87_r5 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            X87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 3 := k87_r3 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ L + (8 * t - 1) - 3 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 3 * (7 * t - 1) ≤ m87 t + 2 := by omega
      have h3' : (L + (8 * t - 1) - 3 * (7 * t - 1)) % 2 = 0 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))))
      have ho : o87 t L = L - 1 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 3 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 1) (o := L - 1 * (7 * t - 1)) hk ho]
        rw [X87_r0hi (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht (by omega) h2',
            c87_r0hi (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht (by omega) h2',
            X87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            c87_r6 (t := t) (k := 1) (o := L - 1 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b2_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : 0 ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1) (h3 : (L - 2 * (7 * t - 1)) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + -(8 * t - 1) + 6 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r6 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            X87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
            c87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + (8 * t - 1)) = 3 := k87_r3 (t := t) (L := L + (8 * t - 1)) (by omega) (by omega)
      have h1' : t ≤ L + (8 * t - 1) - 3 * (7 * t - 1) := by omega
      have h2' : L + (8 * t - 1) - 3 * (7 * t - 1) ≤ t + m87 t := by omega
      have h3' : (L + (8 * t - 1) - 3 * (7 * t - 1) + t) % 2 = 0 := by omega
      have hcl : pred87 t (L + (8 * t - 1)) .east := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + (8 * t - 1)) = L + (8 * t - 1) - 3 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn true .south) = (1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + (8 * t - 1)) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r1 (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht h1' (by omega),
            c87_r1 (t := t) (k := 3) (o := L + (8 * t - 1) - 3 * (7 * t - 1)) ht h1' (by omega),
            X87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
            c87_le (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩

theorem fam16_case_S_b2_eq {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : L - 2 * (7 * t - 1) = m87 t + 2) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 0 := k87_r0 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega)
      have h1' : 6 * t - 1 ≤ L + -(8 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) ≤ m87 t + 1 + 6 * t := by omega
      have h3' : (L + -(8 * t - 1) + 6 * t) % 2 = 1 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 0) (o := L + -(8 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_r6 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            c87_r6 (t := t) (k := 0) (o := L + -(8 * t - 1)) ht h1' h2',
            X87_r0hi (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht (by omega) (by omega),
            c87_r0hi (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht (by omega) (by omega),
            hu]
        clear hk hk' ho ho' hu h1 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega

theorem fam16_case_S_b2_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k87 t L = 2) (h1 : t ≤ L - 2 * (7 * t - 1)) (h2 : L - 2 * (7 * t - 1) ≤ m87 t + 1 + t) (h3 : (L - 2 * (7 * t - 1) + t) % 2 = 0) (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, .south) c).1 ∧       (succPQ (a87 t) (b87 t) (L, .south) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 (succPQ (a87 t) (b87 t) (L, .south) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, .south) c).1 =
        addPoint (phi87 t L) (u34 (turn c .south)) := by
  have hmle : m87 t ≤ t - 3 := m87_le ht
  have hmge : 0 ≤ m87 t := m87_nonneg ht
  obtain ⟨ze, hme⟩ := m87_even (t := t)
  cases c with
    | false =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) false = (L + -(8 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      clear hleg
      have hk' : k87 t (L + -(8 * t - 1)) = 1 := k87_r1 (t := t) (L := L + -(8 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ L + -(8 * t - 1) - 1 * (7 * t - 1) := by omega
      have h2' : L + -(8 * t - 1) - 1 * (7 * t - 1) ≤ m87 t + 1 := by omega
      have h3' : (L + -(8 * t - 1) - 1 * (7 * t - 1)) % 2 = 0 := by omega
      have hcl : pred87 t (L + -(8 * t - 1)) .west := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      have ho : o87 t L = L - 2 * (7 * t - 1) := by simp [o87, hk, b87]
      have ho' : o87 t (L + -(8 * t - 1)) = L + -(8 * t - 1) - 1 * (7 * t - 1) := by simp [o87, hk', b87]
      have hu : u34 (turn false .south) = (-1, 0) := rfl
      exact ⟨hcl, by
        rw [phi87_reduce (t := t) (L := L + -(8 * t - 1)) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) hk' ho',
            phi87_reduce (t := t) (L := L) (k := 2) (o := L - 2 * (7 * t - 1)) hk ho]
        rw [X87_le (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h2',
            c87_le (t := t) (k := 1) (o := L + -(8 * t - 1) - 1 * (7 * t - 1)) ht h2',
            X87_r1 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            c87_r1 (t := t) (k := 2) (o := L - 2 * (7 * t - 1)) ht h1 h2,
            hu]
        clear hk hk' ho ho' hu h1 h2 h3 h1' h2' h3' hmle hmge hme ze hcl
        simp only [b87, a87, addPoint]
        apply Prod.ext <;> omega⟩
    | true =>
      have hsuc : succPQ (a87 t) (b87 t) (L, .south) true = (L + (8 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      clear hsuc
      simp only [cap87] at hleg
      exfalso
      omega


/-! ## 5. The step lemma (dispatch over the 64 class lemmas) -/

/-- **The step lemma.**  Every legal successor of a `pred87` state inside
the window `[0, cap87 t]` is again a `pred87` state, and the potential
advances by exactly the unit displacement of the new heading. -/
theorem phi87_step {t L : Int} {d : Direction} {c : Bool}
    (ht : 4 ≤ t) (hs : pred87 t L d)
    (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, d) c).1 ∧
      (succPQ (a87 t) (b87 t) (L, d) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, d) c).1 (succPQ (a87 t) (b87 t) (L, d) c).2 ∧
      phi87 t (succPQ (a87 t) (b87 t) (L, d) c).1 =
        addPoint (phi87 t L) (u34 (turn c d)) := by
  rcases d with _ | _ | _ | _
  · -- heading north
    simp only [pred87] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b1_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1⟩
      exact fam16_case_N_b1_tm1 (t := t) (L := L) (c := c) ht hk h1 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b1_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b1_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b1_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b1_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b1_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b1_r6 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b2_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b2_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b2_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b2_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b2_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b2_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b2_r6 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b3_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_N_b3_B (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
  · -- heading east
    simp only [pred87] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b1_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b1_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b1_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b1_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b1_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b1_r6 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b2_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b2_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b2_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b2_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b2_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b2_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b2_r6 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b3_A_m2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_E_b3_B (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
  · -- heading south
    simp only [pred87] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b0_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b0_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b0_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b0_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b0_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b0_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b0_r6 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b1_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b1_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b1_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b1_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b1_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b1_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b1_r6 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b2_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1⟩
      exact fam16_case_S_b2_eq (t := t) (L := L) (c := c) ht hk h1 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_S_b2_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
  · -- heading west
    simp only [pred87] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b0_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b0_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b0_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b0_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b0_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b0_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b0_r6 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b1_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b1_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b1_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b1_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b1_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b1_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b1_r6 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam16_case_W_b2_A_mm1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg

/-! ## 6. No drift at depth `cap87 t` and the main theorem -/

/-- **No drift at depth `cap87 t = a + 2b + m`** (`a = 8t-1`, `b = 7t-1`,
`m = 2*((t-1)/2) - 2`). -/
theorem no_drift_of_depth_cap87 {t : Int} {P : Nat} {w : Nat → Bool}
    {M : Int} {n0 : Nat} {H : Int}
    (ht : 4 ≤ t) (hHle : H ≤ cap87 t)
    (hper : wordTrace w (n0 + P) =
      (addPoint (7*t-1, -(8*t-1)) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl (8*t-1) (7*t-1) (wordPos w n0) = M)
    (hmax : ∀ m, lvl (8*t-1) (7*t-1) (wordPos w m) ≤ M)
    (hmin : ∀ m, M - H ≤ lvl (8*t-1) (7*t-1) (wordPos w m)) : False := by
  have hminF : ∀ m, M - cap87 t ≤ lvl (8*t-1) (7*t-1) (wordPos w m) := by
    intro m
    have := hmin m
    omega
  have hleg : ∀ n,
      0 ≤ (sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 n).1 ∧
        (sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 n).1 ≤ cap87 t := by
    intro n
    have h1 := hminF (n0 + n)
    have h2 := hmax (n0 + n)
    dsimp [sigmaPQ]
    omega
  have hmem : ∀ n, pred87 t (sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 n).1
      (sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 n).2 := by
    intro n
    induction n with
    | zero =>
        have h0 : sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 0 = (cap87 t, .east) := by
          dsimp [sigmaPQ, Nat.add_zero]
          rw [hlev0, hdir0]
          exact Prod.ext (by omega) rfl
        rw [h0]
        show pred87 t (cap87 t) .east
        simp only [pred87, cap87]
        have hmge : 0 ≤ m87 t := m87_nonneg ht
        obtain ⟨z87, hm87⟩ := m87_even (t := t)
        have hk : k87 t (22 * t - 3 + m87 t) = 3 := by
          apply k87_r3
          · omega
          · omega
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hk, by omega, by omega, by omega⟩))))))))))))))
    | succ n ih =>
        have hs := sigmaPQ_succ (8*t-1) (7*t-1) (cap87 t) w M n0 n
        have hstep := phi87_step (t := t) (L := (sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 n).1)
          (d := (sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 n).2) (c := w (n0 + n))
          ht ih (by dsimp only [a87, b87]; rw [← hs]; exact hleg (n + 1))
        rw [hs]
        exact hstep.1
  have hstep : ∀ n,
      phi87 t (sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 (n + 1)).1 =
        addPoint (phi87 t (sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 n).1)
          (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hs := sigmaPQ_succ (8*t-1) (7*t-1) (cap87 t) w M n0 n
    have hrec := phi87_step (t := t) (L := (sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 n).1)
      (d := (sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 n).2) (c := w (n0 + n))
      ht (hmem n) (by dsimp only [a87, b87]; rw [← hs]; exact hleg (n + 1))
    have hrec2 := hrec.2
    dsimp only [a87, b87] at hrec2
    rw [hs, hrec2]
    apply congrArg
      (fun z => addPoint (phi87 t (sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 n).1) z)
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n))
          (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    rw [hpos, subPoint_move_u]
    rfl
  have hposP : wordPos w (n0 + P) = addPoint (7*t-1, -(8*t-1)) (wordPos w n0) :=
    congrArg Prod.fst hper
  have hdirP : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
    rw [hper]
  have hlvlv : lvl (8*t-1) (7*t-1) (7*t-1, -(8*t-1)) = 0 := by
    simp only [lvl]
    rw [Int.mul_neg, Int.mul_comm (8*t-1) (7*t-1)]
    omega
  have hperσ : sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 P =
      sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 0 := by
    apply Prod.ext
    · simp only [sigmaPQ, Nat.add_zero, hposP, hdirP, lvl_addPoint, hlvlv]
      omega
    · simp only [sigmaPQ, Nat.add_zero, hdirP]
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (7*t-1, -(8*t-1)) := by
    rw [hposP]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0)
    (σ := fun n => sigmaPQ (8*t-1) (7*t-1) (cap87 t) w M n0 n)
    (Φ := fun L _ => phi87 t L) (P := P) (w := w) (v := (7*t-1, -(8*t-1)))
    hperσ hdrift
    (by
      intro hh
      have := congrArg Prod.fst hh
      simp only [subPoint] at this
      omega)
    hstep

/-- **Exhaustive coverage of admissible offsets.** -/
theorem caseI87_class_covers {t L : Int} {d : Direction} {c : Bool}
    (ht : 4 ≤ t) (hs : pred87 t L d)
    (hleg : 0 ≤ (succPQ (a87 t) (b87 t) (L, d) c).1 ∧
      (succPQ (a87 t) (b87 t) (L, d) c).1 ≤ cap87 t) :
    pred87 t (succPQ (a87 t) (b87 t) (L, d) c).1 (succPQ (a87 t) (b87 t) (L, d) c).2 :=
  (phi87_step ht hs hleg).1

/-- **FULL LINEAR EXCESS.**  `22t - 4 + 2*((t-1)/2) <= H`, i.e.
`a + 2b + E(t)` with `a = 8t-1`, `b = 7t-1` and `E(t) = 2*((t-1)/2) - 1`. -/
theorem caseI87_q6_full_linear_excess {t : Int} {P : Nat} {w : Nat → Bool}
    (ht : 4 ≤ t)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (7*t-1, -(8*t-1)))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl (8*t-1) (7*t-1) (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl (8*t-1) (7*t-1) (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl (8*t-1) (7*t-1) (wordPos (repeatWord P w) m)) :
    22 * t - 4 + 2 * ((t - 1) / 2) ≤ H := by
  by_cases hlt : H < 22 * t - 4 + 2 * ((t - 1) / 2)
  · exfalso
    have hHle : H ≤ cap87 t := by
      unfold cap87 m87
      omega
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := 8*t-1) (b := 7*t-1) (P := P) (w := w) (M := M)
        (by omega) (by omega) h hdrift hMex hmaxP
    have hper := repeatWord_trace_period (P := P) (w := w) h.1 n0
    rw [hdrift] at hper
    exact no_drift_of_depth_cap87 (t := t) (P := P) (w := repeatWord P w)
      (M := M) (n0 := n0) (H := H) ht hHle hper hdir0 hlev0 hmax hH
  · omega

/-- **Base bound recovery.** -/
theorem caseI87_base_bound_recovers {t H : Int}
    (ht : 4 ≤ t) (hsharp : 22 * t - 4 + 2 * ((t - 1) / 2) ≤ H) :
    22 * t - 3 ≤ H := by
  have hdiv : 1 ≤ (t - 1) / 2 := (Int.le_ediv_iff_mul_le (by omega : (0:Int) < 2)).2 (by omega)
  omega

/-! ## 7. Non-vacuity witnesses (closed numerals, `decide` only) -/

theorem witness_root_4 :
    pred87 4 (cap87 4) .east ∧ phi87 4 (cap87 4) = (0, 0) :=
  ⟨by dsimp only [pred87, cap87]; decide, by dsimp only [phi87, cap87]; decide⟩

theorem witness_root_5 :
    pred87 5 (cap87 5) .east ∧ phi87 5 (cap87 5) = (0, 0) :=
  ⟨by dsimp only [pred87, cap87]; decide, by dsimp only [phi87, cap87]; decide⟩



end CaseI87

end LangtonsAnt

/-! ## Axiom audit -/

set_option format.width 200

#print axioms LangtonsAnt.CaseI87.caseI87_q6_full_linear_excess
#print axioms LangtonsAnt.CaseI87.caseI87_base_bound_recovers
#print axioms LangtonsAnt.CaseI87.phi87_step
#print axioms LangtonsAnt.CaseI87.no_drift_of_depth_cap87
#print axioms LangtonsAnt.CaseI87.caseI87_class_covers
#print axioms LangtonsAnt.CaseI87.witness_root_4
#print axioms LangtonsAnt.CaseI87.witness_root_5
#print axioms LangtonsAnt.CaseI87.m87
#print axioms LangtonsAnt.CaseI87.cap87
#print axioms LangtonsAnt.CaseI87.fam16_case_E_b1_r1
#print axioms LangtonsAnt.CaseI87.fam16_case_N_b1_r6
#print axioms LangtonsAnt.CaseI87.fam16_case_S_b1_r6
#print axioms LangtonsAnt.CaseI87.fam16_case_W_b0_r6
