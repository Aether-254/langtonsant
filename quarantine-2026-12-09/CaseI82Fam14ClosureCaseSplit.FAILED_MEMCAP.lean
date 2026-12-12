/-
CaseI82Fam14ClosureCaseSplit.lean -- pure-kernel successor-table closure for
Fam14 (q = 5, r = t - 1), research track D.

Mission.  Close the sharp linear excess bound for the fourteenth Case I family

    Fam14  (a, b) = (7t - 1, 6t - 1),  t >= 4,   q = b div t = 5,  r = t - 1,

with excess law  E(t) = 2*floor((t-1)/2) - 1,  i.e.

    a + 2b + E(t) = 19t - 4 + 2*((t-1)/2) <= H.

STRATEGY (different from the direct potential route).  Instead of one monolithic
piecewise potential and a single giant `phi_step` with `simp only [phi, addPoint]`,
this file formulates the level walk as an explicit FINITE SUCCESSOR TABLE over a
modulo-free offset encoding.  Every reachable state at the boundary depth
`cap82 t = a + 2b + m82 t` (`m82 t = 2*((t-1)/2) - 2`) is one of 56 atomic
classes, each of the shape

    (heading d, band k ∈ {0,1,2,3}, offset run j)  with  o = L - k*b
    and an interval   lo <= o <= hi   plus a parity tag  (o + c*t) % 2 = eps.

Each class is closed by a standalone pure-linear lemma `fam14_case_<i>` (omega
only on Int linear arithmetic, never a division of the offset and never an
unfolding of the assembled potential recurrence).  `phi82_step` merely dispatches
to these lemmas.  The exhaustive cover lemma `caseI82_class_covers` is proved as
a theorem over the class predicates.  `no_drift_of_potential` then forces the
sharp depth bound exactly as in Round 78.

The 56-class table (verified against a Python BFS for t = 4..15, both parities):

  east   : 5 runs in band 1, A + 5 runs in band 2, A + B in band 3   (13)
  north  : A + N_tm1 + 5 runs in band 1, A + 5 runs in band 2, A+B   (15)
  west   : A + 5 runs in band 0, A + 5 runs in band 1, A in band 2   (13)
  south  : A + 5 runs in band 0, A + 5 runs in band 1, A+B_single+R1 (15)

Every class below closes; there is no open-class list for this file (the whole
table is proved).  The potential is the Round-78 staircase with q = 5:

    phi(L) = (X(k,o), k + c(k,o)),
    X = 6o - 6m - 1 - b*j,   c = -7o + 7m - 2 + a*j.

Everything below is pure kernel: no `sorry`, no `axiom`, no `native_decide`, no
`Lean.ofReduceBool`, no `opaque`, no `unsafe`, no `implemented_by`.  `decide` is
used only on closed numerals in the sanity witnesses.

Gate:

  cd /root/langtonsant/scratch-codex/persist-d
  export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
  /usr/local/bin/lean -M1536 -DwarningAsError=true CaseI82Fam14ClosureCaseSplit.lean
-/

import CaseI79EighthFamilyProbe

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace CaseI82

open Structural29 Structural30 Structural31 Structural32 Structural33Pot Structural34Q1

/-! ## 1. Parameters, potential and helpers -/

def a82 (t : Int) : Int := 7 * t - 1
def b82 (t : Int) : Int := 6 * t - 1
def m82 (t : Int) : Int := 2 * ((t - 1) / 2) - 2
def cap82 (t : Int) : Int := 19 * t - 3 + m82 t

/-- The band `k = L / b` (`b = 6t - 1`), a step function with linear cuts. -/
def k82 (t L : Int) : Int :=
  if L ≤ 6 * t - 2 then 0
  else if L ≤ 12 * t - 3 then 1
  else if L ≤ 18 * t - 4 then 2
  else 3

/-- The offset `o = L - k*b`. -/
def o82 (t L : Int) : Int := L - k82 t L * b82 t

/-- Piecewise-linear potential `phi = (X(k,o), k + c(k,o))`, the Round-78
staircase with `q = 5` (six offset runs, the `j` index enters via the step). -/
def X82 (t k o : Int) : Int :=
  if o ≤ m82 t + 1 then 6 * o - 6 * m82 t - 1
  else if o ≤ t - 1 then (if k ≤ 1 then 6 * o - 6 * m82 t - 1 - b82 t else 6 * o - 6 * m82 t - 1)
  else if o ≤ m82 t + 1 + t then 6 * o - 6 * m82 t - 1 - b82 t
  else if o ≤ m82 t + 1 + 2 * t then 6 * o - 6 * m82 t - 1 - 2 * b82 t
  else if o ≤ m82 t + 1 + 3 * t then 6 * o - 6 * m82 t - 1 - 3 * b82 t
  else if o ≤ m82 t + 1 + 4 * t then 6 * o - 6 * m82 t - 1 - 4 * b82 t
  else 6 * o - 6 * m82 t - 1 - 5 * b82 t

def c82 (t k o : Int) : Int :=
  if o ≤ m82 t + 1 then -(7) * o + 7 * m82 t - 2
  else if o ≤ t - 1 then (if k ≤ 1 then -(7) * o + 7 * m82 t - 2 + a82 t else -(7) * o + 7 * m82 t - 2)
  else if o ≤ m82 t + 1 + t then -(7) * o + 7 * m82 t - 2 + a82 t
  else if o ≤ m82 t + 1 + 2 * t then -(7) * o + 7 * m82 t - 2 + 2 * a82 t
  else if o ≤ m82 t + 1 + 3 * t then -(7) * o + 7 * m82 t - 2 + 3 * a82 t
  else if o ≤ m82 t + 1 + 4 * t then -(7) * o + 7 * m82 t - 2 + 4 * a82 t
  else -(7) * o + 7 * m82 t - 2 + 5 * a82 t

def phi82 (t L : Int) : Point :=
  (X82 t (k82 t L) (o82 t L), k82 t L + c82 t (k82 t L) (o82 t L))

/-- Unfold `phi82` once: given the band `k` and offset `o`, the potential is
`(X82 t k o, k + c82 t k o)`.  A single cheap reduction reused everywhere. -/
theorem phi82_reduce {t L k o : Int} (hk : k82 t L = k) (ho : o82 t L = o) :
    phi82 t L = (X82 t k o, k + c82 t k o) := by
  simp only [phi82, hk, ho]

/-! ## 2. Band, offset and potential reduction lemmas -/

syntax "k82c" : tactic
macro_rules
  | `(tactic| k82c) => `(tactic| first | omega | rfl | (split <;> all_goals k82c))

theorem k82_r0 {t L : Int} (ht : 3 ≤ t) (h : L ≤ 6 * t - 2) : k82 t L = 0 := by
  simp only [k82]; k82c

theorem k82_r1 {t L : Int} (ht : 3 ≤ t) (h1 : 6 * t - 1 ≤ L) (h2 : L ≤ 12 * t - 3) : k82 t L = 1 := by
  simp only [k82]; k82c

theorem k82_r2 {t L : Int} (ht : 3 ≤ t) (h1 : 12 * t - 2 ≤ L) (h2 : L ≤ 18 * t - 4) : k82 t L = 2 := by
  simp only [k82]; k82c

theorem k82_r3 {t L : Int} (ht : 3 ≤ t) (h1 : 18 * t - 3 ≤ L) : k82 t L = 3 := by
  simp only [k82]; k82c

theorem m82_nonneg {t : Int} (ht : 4 ≤ t) : 0 ≤ m82 t := by
  unfold m82
  have h : 1 ≤ (t - 1) / 2 := (Int.le_ediv_iff_mul_le (by omega : (0:Int) < 2)).2 (by omega)
  omega

theorem m82_le {t : Int} (ht : 4 ≤ t) : m82 t ≤ t - 3 := by
  unfold m82
  have h : (t - 1) / 2 * 2 ≤ t - 1 := Int.ediv_mul_le (t - 1) (by omega : (2:Int) ≠ 0)
  omega

theorem m82_even {t : Int} : ∃ z : Int, m82 t = 2 * z := by
  unfold m82
  refine ⟨(t - 1) / 2 - 1, ?_⟩
  omega

theorem X82_le {t k o : Int} (ht : 4 ≤ t) (h : o ≤ m82 t + 1) : X82 t k o = 6 * o - 6 * m82 t - 1 := by
  simp [X82, h]

theorem X82_r0hi {t k o : Int} (ht : 4 ≤ t) (hk : 2 ≤ k) (h : o ≤ m82 t + 2) : X82 t k o = 6 * o - 6 * m82 t - 1 := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  by_cases ho : o ≤ m82 t + 1
  · simp [X82, ho]
  · have ho2 : o = m82 t + 2 := by omega
    have hle : o ≤ t - 1 := by omega
    have hk' : ¬ k ≤ 1 := by omega
    simp [X82, ho, hle, hk']

theorem X82_mid {t k o : Int} (ht : 4 ≤ t) (h1 : m82 t + 2 ≤ o) (h2 : o ≤ t - 1) (hk : 2 ≤ k) : X82 t k o = 6 * o - 6 * m82 t - 1 := by
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  have hk' : ¬ k ≤ 1 := by omega
  simp [X82, hneg, h2, hk']

theorem X82_r1lo {t k o : Int} (ht : 4 ≤ t) (hk : k ≤ 1) (h1 : t - 1 ≤ o) (h2 : o ≤ m82 t + 1 + t) : X82 t k o = 6 * o - 6 * m82 t - 1 - b82 t := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  by_cases ho : o ≤ t - 1
  · simp [X82, hneg, ho, hk]
  · have hneg2 : ¬ o ≤ t - 1 := by omega
    simp [X82, hneg, hneg2, h2]

theorem X82_r1 {t k o : Int} (ht : 4 ≤ t) (h1 : t ≤ o) (h2 : o ≤ m82 t + 1 + t) : X82 t k o = 6 * o - 6 * m82 t - 1 - b82 t := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  simp [X82, hneg, hneg2, h2]

theorem X82_r2 {t k o : Int} (ht : 4 ≤ t) (h1 : 2 * t - 1 ≤ o) (h2 : o ≤ m82 t + 1 + 2 * t) : X82 t k o = 6 * o - 6 * m82 t - 1 - 2 * b82 t := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  have hneg3 : ¬ o ≤ m82 t + 1 + t := by omega
  simp [X82, hneg, hneg2, hneg3, h2]

theorem X82_r3 {t k o : Int} (ht : 4 ≤ t) (h1 : 3 * t - 1 ≤ o) (h2 : o ≤ m82 t + 1 + 3 * t) : X82 t k o = 6 * o - 6 * m82 t - 1 - 3 * b82 t := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  have hneg3 : ¬ o ≤ m82 t + 1 + t := by omega
  have hneg4 : ¬ o ≤ m82 t + 1 + 2 * t := by omega
  simp [X82, hneg, hneg2, hneg3, hneg4, h2]

theorem X82_r4 {t k o : Int} (ht : 4 ≤ t) (h1 : 4 * t - 1 ≤ o) (h2 : o ≤ m82 t + 1 + 4 * t) : X82 t k o = 6 * o - 6 * m82 t - 1 - 4 * b82 t := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  have hneg3 : ¬ o ≤ m82 t + 1 + t := by omega
  have hneg4 : ¬ o ≤ m82 t + 1 + 2 * t := by omega
  have hneg5 : ¬ o ≤ m82 t + 1 + 3 * t := by omega
  simp [X82, hneg, hneg2, hneg3, hneg4, hneg5, h2]

theorem X82_r5 {t k o : Int} (ht : 4 ≤ t) (h1 : 5 * t - 1 ≤ o) (h2 : o ≤ m82 t + 1 + 5 * t) : X82 t k o = 6 * o - 6 * m82 t - 1 - 5 * b82 t := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  have hneg3 : ¬ o ≤ m82 t + 1 + t := by omega
  have hneg4 : ¬ o ≤ m82 t + 1 + 2 * t := by omega
  have hneg5 : ¬ o ≤ m82 t + 1 + 3 * t := by omega
  have hneg6 : ¬ o ≤ m82 t + 1 + 4 * t := by omega
  simp [X82, hneg, hneg2, hneg3, hneg4, hneg5, hneg6]

theorem c82_le {t k o : Int} (ht : 4 ≤ t) (h : o ≤ m82 t + 1) : c82 t k o = -(7) * o + 7 * m82 t - 2 := by
  simp [c82, h]

theorem c82_r0hi {t k o : Int} (ht : 4 ≤ t) (hk : 2 ≤ k) (h : o ≤ m82 t + 2) : c82 t k o = -(7) * o + 7 * m82 t - 2 := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  by_cases ho : o ≤ m82 t + 1
  · simp [c82, ho]
  · have ho2 : o = m82 t + 2 := by omega
    have hle : o ≤ t - 1 := by omega
    have hk' : ¬ k ≤ 1 := by omega
    simp [c82, ho, hle, hk']

theorem c82_mid {t k o : Int} (ht : 4 ≤ t) (h1 : m82 t + 2 ≤ o) (h2 : o ≤ t - 1) (hk : 2 ≤ k) : c82 t k o = -(7) * o + 7 * m82 t - 2 := by
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  have hk' : ¬ k ≤ 1 := by omega
  simp [c82, hneg, h2, hk']

theorem c82_r1lo {t k o : Int} (ht : 4 ≤ t) (hk : k ≤ 1) (h1 : t - 1 ≤ o) (h2 : o ≤ m82 t + 1 + t) : c82 t k o = -(7) * o + 7 * m82 t - 2 + a82 t := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  by_cases ho : o ≤ t - 1
  · simp [c82, hneg, ho, hk]
  · have hneg2 : ¬ o ≤ t - 1 := by omega
    simp [c82, hneg, hneg2, h2]

theorem c82_r1 {t k o : Int} (ht : 4 ≤ t) (h1 : t ≤ o) (h2 : o ≤ m82 t + 1 + t) : c82 t k o = -(7) * o + 7 * m82 t - 2 + a82 t := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  simp [c82, hneg, hneg2, h2]

theorem c82_r2 {t k o : Int} (ht : 4 ≤ t) (h1 : 2 * t - 1 ≤ o) (h2 : o ≤ m82 t + 1 + 2 * t) : c82 t k o = -(7) * o + 7 * m82 t - 2 + 2 * a82 t := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  have hneg3 : ¬ o ≤ m82 t + 1 + t := by omega
  simp [c82, hneg, hneg2, hneg3, h2]

theorem c82_r3 {t k o : Int} (ht : 4 ≤ t) (h1 : 3 * t - 1 ≤ o) (h2 : o ≤ m82 t + 1 + 3 * t) : c82 t k o = -(7) * o + 7 * m82 t - 2 + 3 * a82 t := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  have hneg3 : ¬ o ≤ m82 t + 1 + t := by omega
  have hneg4 : ¬ o ≤ m82 t + 1 + 2 * t := by omega
  simp [c82, hneg, hneg2, hneg3, hneg4, h2]

theorem c82_r4 {t k o : Int} (ht : 4 ≤ t) (h1 : 4 * t - 1 ≤ o) (h2 : o ≤ m82 t + 1 + 4 * t) : c82 t k o = -(7) * o + 7 * m82 t - 2 + 4 * a82 t := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  have hneg3 : ¬ o ≤ m82 t + 1 + t := by omega
  have hneg4 : ¬ o ≤ m82 t + 1 + 2 * t := by omega
  have hneg5 : ¬ o ≤ m82 t + 1 + 3 * t := by omega
  simp [c82, hneg, hneg2, hneg3, hneg4, hneg5, h2]

theorem c82_r5 {t k o : Int} (ht : 4 ≤ t) (h1 : 5 * t - 1 ≤ o) (h2 : o ≤ m82 t + 1 + 5 * t) : c82 t k o = -(7) * o + 7 * m82 t - 2 + 5 * a82 t := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hneg : ¬ o ≤ m82 t + 1 := by omega
  have hneg2 : ¬ o ≤ t - 1 := by omega
  have hneg3 : ¬ o ≤ m82 t + 1 + t := by omega
  have hneg4 : ¬ o ≤ m82 t + 1 + 2 * t := by omega
  have hneg5 : ¬ o ≤ m82 t + 1 + 3 * t := by omega
  have hneg6 : ¬ o ≤ m82 t + 1 + 4 * t := by omega
  simp [c82, hneg, hneg2, hneg3, hneg4, hneg5, hneg6]

/-! ## 3. The reachable-state predicate `pred82` (modulo-free offset classes) -/



/-- The reachable states per heading at the top layer `m = m82 t` (`t >= 4`),

enumerated as 56 atomic offset classes `(heading, band, offset run)`.  The

offset is written inline as `L - k*(6*t-1)` so every class fact is a pure

linear omega goal. -/

def pred82 (t L : Int) : Direction → Prop

| .east =>
(k82 t L = 1 ∧ t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + t ∧ ((L - 1 * (6 * t - 1)) + t) % 2 = 0)
      ∨ (k82 t L = 1 ∧ 2 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t ∧ ((L - 1 * (6 * t - 1)) + 2 * t) % 2 = 0)
      ∨ (k82 t L = 1 ∧ 3 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t ∧ ((L - 1 * (6 * t - 1)) + 3 * t) % 2 = 0)
      ∨ (k82 t L = 1 ∧ 4 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t ∧ ((L - 1 * (6 * t - 1)) + 4 * t) % 2 = 0)
      ∨ (k82 t L = 1 ∧ 5 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t ∧ ((L - 1 * (6 * t - 1)) + 5 * t) % 2 = 0)
      ∨ (k82 t L = 2 ∧ 0 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 ∧ ((L - 2 * (6 * t - 1))) % 2 = 1)
      ∨ (k82 t L = 2 ∧ t ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + t ∧ ((L - 2 * (6 * t - 1)) + t) % 2 = 1)
      ∨ (k82 t L = 2 ∧ 2 * t - 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t ∧ ((L - 2 * (6 * t - 1)) + 2 * t) % 2 = 1)
      ∨ (k82 t L = 2 ∧ 3 * t - 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t ∧ ((L - 2 * (6 * t - 1)) + 3 * t) % 2 = 1)
      ∨ (k82 t L = 2 ∧ 4 * t - 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t ∧ ((L - 2 * (6 * t - 1)) + 4 * t) % 2 = 1)
      ∨ (k82 t L = 2 ∧ 5 * t - 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t ∧ ((L - 2 * (6 * t - 1)) + 5 * t) % 2 = 1)
      ∨ (k82 t L = 3 ∧ 0 ≤ (L - 3 * (6 * t - 1)) ∧ (L - 3 * (6 * t - 1)) ≤ m82 t + 2 ∧ ((L - 3 * (6 * t - 1))) % 2 = 0)
      ∨ (k82 t L = 3 ∧ t ≤ (L - 3 * (6 * t - 1)) ∧ (L - 3 * (6 * t - 1)) ≤ t + m82 t ∧ ((L - 3 * (6 * t - 1)) + t) % 2 = 0)
  | .north =>
(k82 t L = 1 ∧ 0 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 ∧ ((L - 1 * (6 * t - 1))) % 2 = 1)
      ∨ (k82 t L = 1 ∧ (L - 1 * (6 * t - 1)) = t - 1)
      ∨ (k82 t L = 1 ∧ t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + t ∧ ((L - 1 * (6 * t - 1)) + t) % 2 = 1)
      ∨ (k82 t L = 1 ∧ 2 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t ∧ ((L - 1 * (6 * t - 1)) + 2 * t) % 2 = 1)
      ∨ (k82 t L = 1 ∧ 3 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t ∧ ((L - 1 * (6 * t - 1)) + 3 * t) % 2 = 1)
      ∨ (k82 t L = 1 ∧ 4 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t ∧ ((L - 1 * (6 * t - 1)) + 4 * t) % 2 = 1)
      ∨ (k82 t L = 1 ∧ 5 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t ∧ ((L - 1 * (6 * t - 1)) + 5 * t) % 2 = 1)
      ∨ (k82 t L = 2 ∧ 0 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 ∧ ((L - 2 * (6 * t - 1))) % 2 = 0)
      ∨ (k82 t L = 2 ∧ t ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + t ∧ ((L - 2 * (6 * t - 1)) + t) % 2 = 0)
      ∨ (k82 t L = 2 ∧ 2 * t - 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t ∧ ((L - 2 * (6 * t - 1)) + 2 * t) % 2 = 0)
      ∨ (k82 t L = 2 ∧ 3 * t - 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t ∧ ((L - 2 * (6 * t - 1)) + 3 * t) % 2 = 0)
      ∨ (k82 t L = 2 ∧ 4 * t - 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t ∧ ((L - 2 * (6 * t - 1)) + 4 * t) % 2 = 0)
      ∨ (k82 t L = 2 ∧ 5 * t - 1 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t ∧ ((L - 2 * (6 * t - 1)) + 5 * t) % 2 = 0)
      ∨ (k82 t L = 3 ∧ 0 ≤ (L - 3 * (6 * t - 1)) ∧ (L - 3 * (6 * t - 1)) ≤ m82 t + 1 ∧ ((L - 3 * (6 * t - 1))) % 2 = 1)
      ∨ (k82 t L = 3 ∧ t ≤ (L - 3 * (6 * t - 1)) ∧ (L - 3 * (6 * t - 1)) ≤ t + m82 t ∧ ((L - 3 * (6 * t - 1)) + t) % 2 = 1)
  | .west =>
(k82 t L = 0 ∧ 0 ≤ L ∧ L ≤ m82 t + 1 ∧ (L) % 2 = 1)
      ∨ (k82 t L = 0 ∧ t - 1 ≤ L ∧ L ≤ m82 t + 1 + t ∧ (L + t) % 2 = 1)
      ∨ (k82 t L = 0 ∧ 2 * t - 1 ≤ L ∧ L ≤ m82 t + 1 + 2 * t ∧ (L + 2 * t) % 2 = 1)
      ∨ (k82 t L = 0 ∧ 3 * t - 1 ≤ L ∧ L ≤ m82 t + 1 + 3 * t ∧ (L + 3 * t) % 2 = 1)
      ∨ (k82 t L = 0 ∧ 4 * t - 1 ≤ L ∧ L ≤ m82 t + 1 + 4 * t ∧ (L + 4 * t) % 2 = 1)
      ∨ (k82 t L = 0 ∧ 5 * t - 1 ≤ L ∧ L ≤ m82 t + 1 + 5 * t ∧ (L + 5 * t) % 2 = 1)
      ∨ (k82 t L = 1 ∧ 0 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 ∧ ((L - 1 * (6 * t - 1))) % 2 = 0)
      ∨ (k82 t L = 1 ∧ t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + t ∧ ((L - 1 * (6 * t - 1)) + t) % 2 = 0)
      ∨ (k82 t L = 1 ∧ 2 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t ∧ ((L - 1 * (6 * t - 1)) + 2 * t) % 2 = 0)
      ∨ (k82 t L = 1 ∧ 3 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t ∧ ((L - 1 * (6 * t - 1)) + 3 * t) % 2 = 0)
      ∨ (k82 t L = 1 ∧ 4 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t ∧ ((L - 1 * (6 * t - 1)) + 4 * t) % 2 = 0)
      ∨ (k82 t L = 1 ∧ 5 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t ∧ ((L - 1 * (6 * t - 1)) + 5 * t) % 2 = 0)
      ∨ (k82 t L = 2 ∧ 0 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t - 1 ∧ ((L - 2 * (6 * t - 1))) % 2 = 1)
  | .south =>
(k82 t L = 0 ∧ 0 ≤ L ∧ L ≤ m82 t + 1 ∧ (L) % 2 = 0)
      ∨ (k82 t L = 0 ∧ t - 1 ≤ L ∧ L ≤ m82 t + 1 + t ∧ (L + t) % 2 = 0)
      ∨ (k82 t L = 0 ∧ 2 * t - 1 ≤ L ∧ L ≤ m82 t + 1 + 2 * t ∧ (L + 2 * t) % 2 = 0)
      ∨ (k82 t L = 0 ∧ 3 * t - 1 ≤ L ∧ L ≤ m82 t + 1 + 3 * t ∧ (L + 3 * t) % 2 = 0)
      ∨ (k82 t L = 0 ∧ 4 * t - 1 ≤ L ∧ L ≤ m82 t + 1 + 4 * t ∧ (L + 4 * t) % 2 = 0)
      ∨ (k82 t L = 0 ∧ 5 * t - 1 ≤ L ∧ L ≤ m82 t + 1 + 5 * t ∧ (L + 5 * t) % 2 = 0)
      ∨ (k82 t L = 1 ∧ 0 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 ∧ ((L - 1 * (6 * t - 1))) % 2 = 1)
      ∨ (k82 t L = 1 ∧ t ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + t ∧ ((L - 1 * (6 * t - 1)) + t) % 2 = 1)
      ∨ (k82 t L = 1 ∧ 2 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t ∧ ((L - 1 * (6 * t - 1)) + 2 * t) % 2 = 1)
      ∨ (k82 t L = 1 ∧ 3 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t ∧ ((L - 1 * (6 * t - 1)) + 3 * t) % 2 = 1)
      ∨ (k82 t L = 1 ∧ 4 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t ∧ ((L - 1 * (6 * t - 1)) + 4 * t) % 2 = 1)
      ∨ (k82 t L = 1 ∧ 5 * t - 1 ≤ (L - 1 * (6 * t - 1)) ∧ (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t ∧ ((L - 1 * (6 * t - 1)) + 5 * t) % 2 = 1)
      ∨ (k82 t L = 2 ∧ 0 ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 ∧ ((L - 2 * (6 * t - 1))) % 2 = 0)
      ∨ (k82 t L = 2 ∧ (L - 2 * (6 * t - 1)) = m82 t + 2)
      ∨ (k82 t L = 2 ∧ t ≤ (L - 2 * (6 * t - 1)) ∧ (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + t ∧ ((L - 2 * (6 * t - 1)) + t) % 2 = 0)



/-! ## 4. The 56 class lemmas `fam14_case_<i>` -/



/-- Each `fam14_case_<i>` is a standalone pure-linear fact: the legal

successor of a state in that class is again in `pred82`, and the potential

`phi82` advances by the unit displacement of the new heading.  Bodies only

reference the `X82_*` / `c82_*` reduction lemmas; no large definition

unfolding. -/

theorem fam14_case_E_b1_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : t ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + t) (h3 : ((L - 1 * (6 * t - 1)) + t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega)
      have h1' : t - 1 ≤ (L + -(6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1)) ≤ m82 t + 1 + t := by omega
      have h3' : ((L + -(6 * t - 1)) + t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(6 * t - 1))) = 6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1lo (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht (by omega) h1' h2'
        have hc' : c82 t 0 ((L + -(6 * t - 1))) = -(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1lo (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht (by omega) h1' h2'
        have hu : u34 (turn false .east) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - b82 t, 0 + (-(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 0) (o := (L + -(6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ (L + (6 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + t := by omega
      have h3' : ((L + (6 * t - 1) - 2 * (6 * t - 1)) + t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .east) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 2 + (-(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_E_b1_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t) (h3 : ((L - 1 * (6 * t - 1)) + 2 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + -(6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + -(6 * t - 1)) + 2 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(6 * t - 1))) = 6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(6 * t - 1))) = -(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .east) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 0 + (-(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 0) (o := (L + -(6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + (6 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + (6 * t - 1) - 2 * (6 * t - 1)) + 2 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .east) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 2 + (-(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_E_b1_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t) (h3 : ((L - 1 * (6 * t - 1)) + 3 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ (L + -(6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1)) ≤ m82 t + 1 + 3 * t := by omega
      have h3' : ((L + -(6 * t - 1)) + 3 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(6 * t - 1))) = 6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(6 * t - 1))) = -(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .east) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 0 + (-(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 0) (o := (L + -(6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ (L + (6 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t := by omega
      have h3' : ((L + (6 * t - 1) - 2 * (6 * t - 1)) + 3 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .east) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 2 + (-(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_E_b1_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t) (h3 : ((L - 1 * (6 * t - 1)) + 4 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ (L + -(6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1)) ≤ m82 t + 1 + 4 * t := by omega
      have h3' : ((L + -(6 * t - 1)) + 4 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(6 * t - 1))) = 6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(6 * t - 1))) = -(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .east) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 0 + (-(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 0) (o := (L + -(6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ (L + (6 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t := by omega
      have h3' : ((L + (6 * t - 1) - 2 * (6 * t - 1)) + 4 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .east) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 2 + (-(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_E_b1_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t) (h3 : ((L - 1 * (6 * t - 1)) + 5 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + -(6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + -(6 * t - 1)) + 5 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(6 * t - 1))) = 6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(6 * t - 1))) = -(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .east) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 0 + (-(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 0) (o := (L + -(6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + (6 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + (6 * t - 1) - 2 * (6 * t - 1)) + 5 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .east) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 2 + (-(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_E_b2_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : 0 ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1) (h3 : ((L - 2 * (6 * t - 1))) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 := by omega
      have h3' : ((L + -(6 * t - 1) - 1 * (6 * t - 1))) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h2
        have hx' : X82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h2'
        have hc' : c82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h2'
        have hu : u34 (turn false .east) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1, 1 + (-(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 3 := k82_r3 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ (L + (6 * t - 1) - 3 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 3 * (6 * t - 1)) ≤ m82 t + 1 := by omega
      have h3' : ((L + (6 * t - 1) - 3 * (6 * t - 1))) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 3 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h2
        have hx' : X82 t 3 ((L + (6 * t - 1) - 3 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (6 * t - 1))) ht h2'
        have hc' : c82 t 3 ((L + (6 * t - 1) - 3 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (6 * t - 1))) ht h2'
        have hu : u34 (turn true .east) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1, 3 + (-(7) * (L + (6 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 3) (o := (L + (6 * t - 1) - 3 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_E_b2_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : t ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + t) (h3 : ((L - 2 * (6 * t - 1)) + t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + t := by omega
      have h3' : ((L + -(6 * t - 1) - 1 * (6 * t - 1)) + t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .east) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      by_cases hle : (L - 2 * (6 * t - 1)) ≤ m82 t + t
      · 
        have hk' : k82 t (L + (6 * t - 1)) = 3 := k82_r3 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega)
        have h1' : t ≤ (L + (6 * t - 1) - 3 * (6 * t - 1)) := by omega
        have h2' : (L + (6 * t - 1) - 3 * (6 * t - 1)) ≤ t + m82 t := by omega
        have h3' : ((L + (6 * t - 1) - 3 * (6 * t - 1)) + t) % 2 = 1 := by omega
        refine ⟨?_, ?_⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))))
        · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
          have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 3 * (6 * t - 1)) := by simp [o82, hk', b82]
          have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
          have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
          have hx' : X82 t 3 ((L + (6 * t - 1) - 3 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (6 * t - 1))) ht h1' h2'
          have hc' : c82 t 3 ((L + (6 * t - 1) - 3 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (6 * t - 1))) ht h1' h2'
          have hu : u34 (turn true .east) = (0, 1) := rfl
          have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
            rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
          have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 3 + (-(7) * (L + (6 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
            rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 3) (o := (L + (6 * t - 1) - 3 * (6 * t - 1))) hk' ho', hx', hc']
          rw [hp, hp', hu]
          simp only [addPoint]
          apply Prod.ext <;> omega
      · exfalso
        omega

theorem fam14_case_E_b2_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : 2 * t - 1 ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t) (h3 : ((L - 2 * (6 * t - 1)) + 2 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + -(6 * t - 1) - 1 * (6 * t - 1)) + 2 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .east) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 1 + (-(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_E_b2_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : 3 * t - 1 ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t) (h3 : ((L - 2 * (6 * t - 1)) + 3 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t := by omega
      have h3' : ((L + -(6 * t - 1) - 1 * (6 * t - 1)) + 3 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .east) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 1 + (-(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_E_b2_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : 4 * t - 1 ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t) (h3 : ((L - 2 * (6 * t - 1)) + 4 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t := by omega
      have h3' : ((L + -(6 * t - 1) - 1 * (6 * t - 1)) + 4 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .east) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 1 + (-(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_E_b2_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : 5 * t - 1 ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t) (h3 : ((L - 2 * (6 * t - 1)) + 5 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + -(6 * t - 1) - 1 * (6 * t - 1)) + 5 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .east) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 1 + (-(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_E_b3_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 3) (h1 : 0 ≤ (L - 3 * (6 * t - 1))) (h2 : (L - 3 * (6 * t - 1)) ≤ m82 t + 2) (h3 : ((L - 3 * (6 * t - 1))) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      by_cases hle : (L - 3 * (6 * t - 1)) ≤ m82 t + 1
      · 
        have hk' : k82 t (L + -(6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega) (by omega)
        have h1' : 0 ≤ (L + -(6 * t - 1) - 2 * (6 * t - 1)) := by omega
        have h2' : (L + -(6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 := by omega
        have h3' : ((L + -(6 * t - 1) - 2 * (6 * t - 1))) % 2 = 0 := by omega
        refine ⟨?_, ?_⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))
        · have ho : o82 t L = (L - 3 * (6 * t - 1)) := by simp [o82, hk, b82]
          have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
          have hx : X82 t 3 ((L - 3 * (6 * t - 1))) = 6 * (L - 3 * (6 * t - 1)) - 6 * m82 t - 1 := X82_r0hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) h2
          have hc : c82 t 3 ((L - 3 * (6 * t - 1))) = -(7) * (L - 3 * (6 * t - 1)) + 7 * m82 t - 2 := c82_r0hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) h2
          have hx' : X82 t 2 ((L + -(6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + -(6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 2) (o := (L + -(6 * t - 1) - 2 * (6 * t - 1))) ht h2'
          have hc' : c82 t 2 ((L + -(6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + -(6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 2) (o := (L + -(6 * t - 1) - 2 * (6 * t - 1))) ht h2'
          have hu : u34 (turn false .east) = (0, -1) := rfl
          have hp : phi82 t L = (6 * (L - 3 * (6 * t - 1)) - 6 * m82 t - 1, 3 + (-(7) * (L - 3 * (6 * t - 1)) + 7 * m82 t - 2)) := by
            rw [phi82_reduce (t := t) (L := L) (k := 3) (o := (L - 3 * (6 * t - 1))) hk ho, hx, hc]
          have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L + -(6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
            rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 2) (o := (L + -(6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
          rw [hp, hp', hu]
          simp only [addPoint]
          apply Prod.ext <;> omega
      · 
        have hk' : k82 t (L + -(6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega) (by omega)
        have h1' : (L + -(6 * t - 1) - 2 * (6 * t - 1)) = m82 t + 2 := by omega
        refine ⟨?_, ?_⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' h1'))))))))))))))
        · have ho : o82 t L = (L - 3 * (6 * t - 1)) := by simp [o82, hk, b82]
          have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
          have hx : X82 t 3 ((L - 3 * (6 * t - 1))) = 6 * (L - 3 * (6 * t - 1)) - 6 * m82 t - 1 := X82_r0hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) h2
          have hc : c82 t 3 ((L - 3 * (6 * t - 1))) = -(7) * (L - 3 * (6 * t - 1)) + 7 * m82 t - 2 := c82_r0hi (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht (by omega) h2
          have hx' : X82 t 2 ((L + -(6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + -(6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_r0hi (t := t) (k := 2) (o := (L + -(6 * t - 1) - 2 * (6 * t - 1))) ht (by omega) (by omega)
          have hc' : c82 t 2 ((L + -(6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + -(6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_r0hi (t := t) (k := 2) (o := (L + -(6 * t - 1) - 2 * (6 * t - 1))) ht (by omega) (by omega)
          have hu : u34 (turn false .east) = (0, -1) := rfl
          have hp : phi82 t L = (6 * (L - 3 * (6 * t - 1)) - 6 * m82 t - 1, 3 + (-(7) * (L - 3 * (6 * t - 1)) + 7 * m82 t - 2)) := by
            rw [phi82_reduce (t := t) (L := L) (k := 3) (o := (L - 3 * (6 * t - 1))) hk ho, hx, hc]
          have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L + -(6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
            rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 2) (o := (L + -(6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
          rw [hp, hp', hu]
          simp only [addPoint]
          apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_E_b3_B {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 3) (h1 : t ≤ (L - 3 * (6 * t - 1))) (h2 : (L - 3 * (6 * t - 1)) ≤ t + m82 t) (h3 : ((L - 3 * (6 * t - 1)) + t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .east) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .east) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 (succPQ (a82 t) (b82 t) (L, .east) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .east) c).1 =
        addPoint (phi82 t L) (u34 (turn c .east)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) false = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ (L + -(6 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + t := by omega
      have h3' : ((L + -(6 * t - 1) - 2 * (6 * t - 1)) + t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))))
      · have ho : o82 t L = (L - 3 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 3 ((L - 3 * (6 * t - 1))) = 6 * (L - 3 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 3 ((L - 3 * (6 * t - 1))) = -(7) * (L - 3 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + -(6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + -(6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 2) (o := (L + -(6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + -(6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + -(6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 2) (o := (L + -(6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .east) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 3 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 3 + (-(7) * (L - 3 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 3) (o := (L - 3 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 2 + (-(7) * (L + -(6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 2) (o := (L + -(6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .east) true = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_N_b1_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 0 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1) (h3 : ((L - 1 * (6 * t - 1))) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ (L + (7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + t := by omega
      have h3' : ((L + (7 * t - 1) - 2 * (6 * t - 1)) + t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h2
        have hx' : X82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .north) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 2 + (-(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_N_b1_tm1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : (L - 1 * (6 * t - 1)) = t - 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + (7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + (7 * t - 1) - 2 * (6 * t - 1)) + 2 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1lo (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
        have hx' : X82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .north) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 2 + (-(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_N_b1_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : t ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + t) (h3 : ((L - 1 * (6 * t - 1)) + t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + (7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + (7 * t - 1) - 2 * (6 * t - 1)) + 2 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .north) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 2 + (-(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 := by omega
      have h3' : ((L + -(7 * t - 1))) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h2'
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_N_b1_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t) (h3 : ((L - 1 * (6 * t - 1)) + 2 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ (L + (7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t := by omega
      have h3' : ((L + (7 * t - 1) - 2 * (6 * t - 1)) + 3 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .north) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 2 + (-(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : t - 1 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 + t := by omega
      have h3' : ((L + -(7 * t - 1)) + t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1lo (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht (by omega) h1' h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1lo (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht (by omega) h1' h2'
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - b82 t, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_N_b1_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t) (h3 : ((L - 1 * (6 * t - 1)) + 3 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ (L + (7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t := by omega
      have h3' : ((L + (7 * t - 1) - 2 * (6 * t - 1)) + 4 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .north) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 2 + (-(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + -(7 * t - 1)) + 2 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_N_b1_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t) (h3 : ((L - 1 * (6 * t - 1)) + 4 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + (7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + (7 * t - 1) - 2 * (6 * t - 1)) + 5 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .north) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 2 + (-(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 + 3 * t := by omega
      have h3' : ((L + -(7 * t - 1)) + 3 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_N_b1_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t) (h3 : ((L - 1 * (6 * t - 1)) + 5 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 3 := k82_r3 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ (L + (7 * t - 1) - 3 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 3 * (6 * t - 1)) ≤ m82 t + 2 := by omega
      have h3' : ((L + (7 * t - 1) - 3 * (6 * t - 1))) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 3 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 3 ((L + (7 * t - 1) - 3 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1 := X82_r0hi (t := t) (k := 3) (o := (L + (7 * t - 1) - 3 * (6 * t - 1))) ht (by omega) h2'
        have hc' : c82 t 3 ((L + (7 * t - 1) - 3 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2 := c82_r0hi (t := t) (k := 3) (o := (L + (7 * t - 1) - 3 * (6 * t - 1))) ht (by omega) h2'
        have hu : u34 (turn false .north) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1, 3 + (-(7) * (L + (7 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 3) (o := (L + (7 * t - 1) - 3 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 + 4 * t := by omega
      have h3' : ((L + -(7 * t - 1)) + 4 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_N_b2_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : 0 ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1) (h3 : ((L - 2 * (6 * t - 1))) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 3 := k82_r3 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega)
      have h1' : t ≤ (L + (7 * t - 1) - 3 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 3 * (6 * t - 1)) ≤ t + m82 t := by omega
      have h3' : ((L + (7 * t - 1) - 3 * (6 * t - 1)) + t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 3 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h2
        have hx' : X82 t 3 ((L + (7 * t - 1) - 3 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 3) (o := (L + (7 * t - 1) - 3 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 3 ((L + (7 * t - 1) - 3 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 3) (o := (L + (7 * t - 1) - 3 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .north) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 3 + (-(7) * (L + (7 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 3) (o := (L + (7 * t - 1) - 3 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + -(7 * t - 1)) + 5 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h2
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_N_b2_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : t ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + t) (h3 : ((L - 2 * (6 * t - 1)) + t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 := by omega
      have h3' : ((L + -(7 * t - 1) - 1 * (6 * t - 1))) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h2'
        have hc' : c82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h2'
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1, 1 + (-(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_N_b2_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : 2 * t - 1 ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t) (h3 : ((L - 2 * (6 * t - 1)) + 2 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + t := by omega
      have h3' : ((L + -(7 * t - 1) - 1 * (6 * t - 1)) + t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_N_b2_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : 3 * t - 1 ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t) (h3 : ((L - 2 * (6 * t - 1)) + 3 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + -(7 * t - 1) - 1 * (6 * t - 1)) + 2 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 1 + (-(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_N_b2_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : 4 * t - 1 ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t) (h3 : ((L - 2 * (6 * t - 1)) + 4 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t := by omega
      have h3' : ((L + -(7 * t - 1) - 1 * (6 * t - 1)) + 3 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 1 + (-(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_N_b2_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : 5 * t - 1 ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t) (h3 : ((L - 2 * (6 * t - 1)) + 5 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t := by omega
      have h3' : ((L + -(7 * t - 1) - 1 * (6 * t - 1)) + 4 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 1 + (-(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_N_b3_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 3) (h1 : 0 ≤ (L - 3 * (6 * t - 1))) (h2 : (L - 3 * (6 * t - 1)) ≤ m82 t + 1) (h3 : ((L - 3 * (6 * t - 1))) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + -(7 * t - 1) - 1 * (6 * t - 1)) + 5 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))
      · have ho : o82 t L = (L - 3 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 3 ((L - 3 * (6 * t - 1))) = 6 * (L - 3 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht h2
        have hc : c82 t 3 ((L - 3 * (6 * t - 1))) = -(7) * (L - 3 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht h2
        have hx' : X82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 3 * (6 * t - 1)) - 6 * m82 t - 1, 3 + (-(7) * (L - 3 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 3) (o := (L - 3 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 1 + (-(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_N_b3_B {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 3) (h1 : t ≤ (L - 3 * (6 * t - 1))) (h2 : (L - 3 * (6 * t - 1)) ≤ t + m82 t) (h3 : ((L - 3 * (6 * t - 1)) + t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .north) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .north) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 (succPQ (a82 t) (b82 t) (L, .north) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .north) c).1 =
        addPoint (phi82 t L) (u34 (turn c .north)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) false = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .north) true = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ (L + -(7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t - 1 := by omega
      have h3' : ((L + -(7 * t - 1) - 2 * (6 * t - 1))) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))
      · have ho : o82 t L = (L - 3 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 3 ((L - 3 * (6 * t - 1))) = 6 * (L - 3 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 3 ((L - 3 * (6 * t - 1))) = -(7) * (L - 3 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 3) (o := (L - 3 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + -(7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + -(7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 2) (o := (L + -(7 * t - 1) - 2 * (6 * t - 1))) ht (by omega)
        have hc' : c82 t 2 ((L + -(7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + -(7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 2) (o := (L + -(7 * t - 1) - 2 * (6 * t - 1))) ht (by omega)
        have hu : u34 (turn true .north) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 3 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 3 + (-(7) * (L - 3 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 3) (o := (L - 3 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L + -(7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 2) (o := (L + -(7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_W_b0_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 0) (h1 : 0 ≤ L) (h2 : L ≤ m82 t + 1) (h3 : (L) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ (L + (6 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 := by omega
      have h3' : ((L + (6 * t - 1) - 1 * (6 * t - 1))) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))
      · have ho : o82 t L = L := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 := X82_le (t := t) (k := 0) (o := L) ht h2
        have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 := c82_le (t := t) (k := 0) (o := L) ht h2
        have hx' : X82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht h2'
        have hc' : c82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht h2'
        have hu : u34 (turn false .west) = (0, 1) := rfl
        have hp : phi82 t L = (6 * L - 6 * m82 t - 1, 0 + (-(7) * L + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1, 1 + (-(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_W_b0_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 0) (h1 : t - 1 ≤ L) (h2 : L ≤ m82 t + 1 + t) (h3 : (L + t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      by_cases hle : L ≤ t - 1
      · 
        have hk' : k82 t (L + (6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
        have h1' : (L + (6 * t - 1) - 1 * (6 * t - 1)) = t - 1 := by omega
        refine ⟨?_, ?_⟩
        · exact Or.inr (Or.inl (And.intro hk' h1'))
        · have ho : o82 t L = L := by simp [o82, hk, b82]
          have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
          have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 - b82 t := X82_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2
          have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 + a82 t := c82_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2
          have hx' : X82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1lo (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
          have hc' : c82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1lo (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht (by omega) (by omega) (by omega)
          have hu : u34 (turn false .west) = (0, 1) := rfl
          have hp : phi82 t L = (6 * L - 6 * m82 t - 1 - b82 t, 0 + (-(7) * L + 7 * m82 t - 2 + a82 t)) := by
            rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
          have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
            rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
          rw [hp, hp', hu]
          simp only [addPoint]
          apply Prod.ext <;> omega
      · 
        have hk' : k82 t (L + (6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
        have h1' : t ≤ (L + (6 * t - 1) - 1 * (6 * t - 1)) := by omega
        have h2' : (L + (6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + t := by omega
        have h3' : ((L + (6 * t - 1) - 1 * (6 * t - 1)) + t) % 2 = 1 := by omega
        refine ⟨?_, ?_⟩
        · exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))
        · have ho : o82 t L = L := by simp [o82, hk, b82]
          have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
          have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 - b82 t := X82_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2
          have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 + a82 t := c82_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2
          have hx' : X82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
          have hc' : c82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
          have hu : u34 (turn false .west) = (0, 1) := rfl
          have hp : phi82 t L = (6 * L - 6 * m82 t - 1 - b82 t, 0 + (-(7) * L + 7 * m82 t - 2 + a82 t)) := by
            rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
          have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
            rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
          rw [hp, hp', hu]
          simp only [addPoint]
          apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_W_b0_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 0) (h1 : 2 * t - 1 ≤ L) (h2 : L ≤ m82 t + 1 + 2 * t) (h3 : (L + 2 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + (6 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + (6 * t - 1) - 1 * (6 * t - 1)) + 2 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))
      · have ho : o82 t L = L := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 0) (o := L) ht h1 h2
        have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 0) (o := L) ht h1 h2
        have hx' : X82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .west) = (0, 1) := rfl
        have hp : phi82 t L = (6 * L - 6 * m82 t - 1 - 2 * b82 t, 0 + (-(7) * L + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 1 + (-(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_W_b0_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 0) (h1 : 3 * t - 1 ≤ L) (h2 : L ≤ m82 t + 1 + 3 * t) (h3 : (L + 3 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ (L + (6 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t := by omega
      have h3' : ((L + (6 * t - 1) - 1 * (6 * t - 1)) + 3 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))
      · have ho : o82 t L = L := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 0) (o := L) ht h1 h2
        have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 0) (o := L) ht h1 h2
        have hx' : X82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .west) = (0, 1) := rfl
        have hp : phi82 t L = (6 * L - 6 * m82 t - 1 - 3 * b82 t, 0 + (-(7) * L + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 1 + (-(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_W_b0_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 0) (h1 : 4 * t - 1 ≤ L) (h2 : L ≤ m82 t + 1 + 4 * t) (h3 : (L + 4 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ (L + (6 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t := by omega
      have h3' : ((L + (6 * t - 1) - 1 * (6 * t - 1)) + 4 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      · have ho : o82 t L = L := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 0) (o := L) ht h1 h2
        have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 0) (o := L) ht h1 h2
        have hx' : X82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .west) = (0, 1) := rfl
        have hp : phi82 t L = (6 * L - 6 * m82 t - 1 - 4 * b82 t, 0 + (-(7) * L + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 1 + (-(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_W_b0_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 0) (h1 : 5 * t - 1 ≤ L) (h2 : L ≤ m82 t + 1 + 5 * t) (h3 : (L + 5 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + (6 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + (6 * t - 1) - 1 * (6 * t - 1)) + 5 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      · have ho : o82 t L = L := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 0) (o := L) ht h1 h2
        have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 0) (o := L) ht h1 h2
        have hx' : X82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + (6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .west) = (0, 1) := rfl
        have hp : phi82 t L = (6 * L - 6 * m82 t - 1 - 5 * b82 t, 0 + (-(7) * L + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 1 + (-(7) * (L + (6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 1) (o := (L + (6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_W_b1_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 0 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1) (h3 : ((L - 1 * (6 * t - 1))) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ (L + (6 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 := by omega
      have h3' : ((L + (6 * t - 1) - 2 * (6 * t - 1))) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h2
        have hx' : X82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h2'
        have hc' : c82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h2'
        have hu : u34 (turn false .west) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ (L + -(6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1)) ≤ m82 t + 1 := by omega
      have h3' : ((L + -(6 * t - 1))) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h2
        have hx' : X82 t 0 ((L + -(6 * t - 1))) = 6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h2'
        have hc' : c82 t 0 ((L + -(6 * t - 1))) = -(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h2'
        have hu : u34 (turn true .west) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1)) - 6 * m82 t - 1, 0 + (-(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 0) (o := (L + -(6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_W_b1_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : t ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + t) (h3 : ((L - 1 * (6 * t - 1)) + t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ (L + (6 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + t := by omega
      have h3' : ((L + (6 * t - 1) - 2 * (6 * t - 1)) + t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .west) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 2 + (-(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega)
      have h1' : t - 1 ≤ (L + -(6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1)) ≤ m82 t + 1 + t := by omega
      have h3' : ((L + -(6 * t - 1)) + t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(6 * t - 1))) = 6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1lo (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht (by omega) h1' h2'
        have hc' : c82 t 0 ((L + -(6 * t - 1))) = -(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1lo (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht (by omega) h1' h2'
        have hu : u34 (turn true .west) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - b82 t, 0 + (-(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 0) (o := (L + -(6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_W_b1_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t) (h3 : ((L - 1 * (6 * t - 1)) + 2 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + (6 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + (6 * t - 1) - 2 * (6 * t - 1)) + 2 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .west) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 2 + (-(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + -(6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + -(6 * t - 1)) + 2 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(6 * t - 1))) = 6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(6 * t - 1))) = -(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .west) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 0 + (-(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 0) (o := (L + -(6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_W_b1_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t) (h3 : ((L - 1 * (6 * t - 1)) + 3 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ (L + (6 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t := by omega
      have h3' : ((L + (6 * t - 1) - 2 * (6 * t - 1)) + 3 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .west) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 2 + (-(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ (L + -(6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1)) ≤ m82 t + 1 + 3 * t := by omega
      have h3' : ((L + -(6 * t - 1)) + 3 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(6 * t - 1))) = 6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(6 * t - 1))) = -(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .west) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 0 + (-(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 0) (o := (L + -(6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_W_b1_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t) (h3 : ((L - 1 * (6 * t - 1)) + 4 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ (L + (6 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t := by omega
      have h3' : ((L + (6 * t - 1) - 2 * (6 * t - 1)) + 4 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .west) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 2 + (-(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ (L + -(6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1)) ≤ m82 t + 1 + 4 * t := by omega
      have h3' : ((L + -(6 * t - 1)) + 4 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(6 * t - 1))) = 6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(6 * t - 1))) = -(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .west) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 0 + (-(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 0) (o := (L + -(6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_W_b1_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t) (h3 : ((L - 1 * (6 * t - 1)) + 5 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + (6 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + (6 * t - 1) - 2 * (6 * t - 1)) + 5 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (6 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .west) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 2 + (-(7) * (L + (6 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 2) (o := (L + (6 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + -(6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + -(6 * t - 1)) + 5 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(6 * t - 1))) = 6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(6 * t - 1))) = -(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 0) (o := (L + -(6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .west) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 0 + (-(7) * (L + -(6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 0) (o := (L + -(6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_W_b2_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : 0 ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t - 1) (h3 : ((L - 2 * (6 * t - 1))) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .west) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .west) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 (succPQ (a82 t) (b82 t) (L, .west) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .west) c).1 =
        addPoint (phi82 t L) (u34 (turn c .west)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) false = (L + (6 * t - 1), .north) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (6 * t - 1)) = 3 := k82_r3 (t := t) (L := L + (6 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ (L + (6 * t - 1) - 3 * (6 * t - 1)) := by omega
      have h2' : (L + (6 * t - 1) - 3 * (6 * t - 1)) ≤ m82 t + 1 := by omega
      have h3' : ((L + (6 * t - 1) - 3 * (6 * t - 1))) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (6 * t - 1)) = (L + (6 * t - 1) - 3 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
        have hx' : X82 t 3 ((L + (6 * t - 1) - 3 * (6 * t - 1))) = 6 * (L + (6 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (6 * t - 1))) ht h2'
        have hc' : c82 t 3 ((L + (6 * t - 1) - 3 * (6 * t - 1))) = -(7) * (L + (6 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 3) (o := (L + (6 * t - 1) - 3 * (6 * t - 1))) ht h2'
        have hu : u34 (turn false .west) = (0, 1) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (6 * t - 1)) = (6 * (L + (6 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1, 3 + (-(7) * (L + (6 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + (6 * t - 1)) (k := 3) (o := (L + (6 * t - 1) - 3 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .west) true = (L + -(6 * t - 1), .south) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(6 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(6 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(6 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 := by omega
      have h3' : ((L + -(6 * t - 1) - 1 * (6 * t - 1))) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(6 * t - 1)) = (L + -(6 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega)
        have hx' : X82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h2'
        have hc' : c82 t 1 ((L + -(6 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) ht h2'
        have hu : u34 (turn true .west) = (0, -1) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(6 * t - 1)) = (6 * (L + -(6 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1, 1 + (-(7) * (L + -(6 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + -(6 * t - 1)) (k := 1) (o := (L + -(6 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b0_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 0) (h1 : 0 ≤ L) (h2 : L ≤ m82 t + 1) (h3 : (L) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 1 := k82_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ (L + (7 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + t := by omega
      have h3' : ((L + (7 * t - 1) - 1 * (6 * t - 1)) + t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))
      · have ho : o82 t L = L := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 := X82_le (t := t) (k := 0) (o := L) ht h2
        have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 := c82_le (t := t) (k := 0) (o := L) ht h2
        have hx' : X82 t 1 ((L + (7 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + (7 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * L - 6 * m82 t - 1, 0 + (-(7) * L + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L + (7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b0_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 0) (h1 : t - 1 ≤ L) (h2 : L ≤ m82 t + 1 + t) (h3 : (L + t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 1 := k82_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + (7 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + (7 * t - 1) - 1 * (6 * t - 1)) + 2 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))
      · have ho : o82 t L = L := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 - b82 t := X82_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2
        have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 + a82 t := c82_r1lo (t := t) (k := 0) (o := L) ht (by omega) h1 h2
        have hx' : X82 t 1 ((L + (7 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + (7 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * L - 6 * m82 t - 1 - b82 t, 0 + (-(7) * L + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 1 + (-(7) * (L + (7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b0_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 0) (h1 : 2 * t - 1 ≤ L) (h2 : L ≤ m82 t + 1 + 2 * t) (h3 : (L + 2 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 1 := k82_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ (L + (7 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t := by omega
      have h3' : ((L + (7 * t - 1) - 1 * (6 * t - 1)) + 3 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))
      · have ho : o82 t L = L := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 0) (o := L) ht h1 h2
        have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 0) (o := L) ht h1 h2
        have hx' : X82 t 1 ((L + (7 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + (7 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * L - 6 * m82 t - 1 - 2 * b82 t, 0 + (-(7) * L + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 1 + (-(7) * (L + (7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b0_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 0) (h1 : 3 * t - 1 ≤ L) (h2 : L ≤ m82 t + 1 + 3 * t) (h3 : (L + 3 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 1 := k82_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ (L + (7 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t := by omega
      have h3' : ((L + (7 * t - 1) - 1 * (6 * t - 1)) + 4 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))
      · have ho : o82 t L = L := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 0) (o := L) ht h1 h2
        have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 0) (o := L) ht h1 h2
        have hx' : X82 t 1 ((L + (7 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + (7 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * L - 6 * m82 t - 1 - 3 * b82 t, 0 + (-(7) * L + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 1 + (-(7) * (L + (7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b0_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 0) (h1 : 4 * t - 1 ≤ L) (h2 : L ≤ m82 t + 1 + 4 * t) (h3 : (L + 4 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 1 := k82_r1 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + (7 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + (7 * t - 1) - 1 * (6 * t - 1)) + 5 * t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))
      · have ho : o82 t L = L := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 0) (o := L) ht h1 h2
        have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 0) (o := L) ht h1 h2
        have hx' : X82 t 1 ((L + (7 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 1 ((L + (7 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * L - 6 * m82 t - 1 - 4 * b82 t, 0 + (-(7) * L + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 1 + (-(7) * (L + (7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 1) (o := (L + (7 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b0_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 0) (h1 : 5 * t - 1 ≤ L) (h2 : L ≤ m82 t + 1 + 5 * t) (h3 : (L + 5 * t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ (L + (7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 := by omega
      have h3' : ((L + (7 * t - 1) - 2 * (6 * t - 1))) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      · have ho : o82 t L = L := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 0 (L) = 6 * L - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 0) (o := L) ht h1 h2
        have hc : c82 t 0 (L) = -(7) * L + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 0) (o := L) ht h1 h2
        have hx' : X82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h2'
        have hc' : c82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * L - 6 * m82 t - 1 - 5 * b82 t, 0 + (-(7) * L + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 0) (o := L) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b1_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 0 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1) (h3 : ((L - 1 * (6 * t - 1))) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : t ≤ (L + (7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + t := by omega
      have h3' : ((L + (7 * t - 1) - 2 * (6 * t - 1)) + t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h2
        have hx' : X82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 2 + (-(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b1_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : t ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + t) (h3 : ((L - 1 * (6 * t - 1)) + t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 := by omega
      have h3' : ((L + -(7 * t - 1))) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h2'
        have hu : u34 (turn false .south) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + (7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + (7 * t - 1) - 2 * (6 * t - 1)) + 2 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 2 + (-(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b1_r2 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 2 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 2 * t) (h3 : ((L - 1 * (6 * t - 1)) + 2 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : t - 1 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 + t := by omega
      have h3' : ((L + -(7 * t - 1)) + t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1lo (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht (by omega) h1' h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1lo (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht (by omega) h1' h2'
        have hu : u34 (turn false .south) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - b82 t, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ (L + (7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t := by omega
      have h3' : ((L + (7 * t - 1) - 2 * (6 * t - 1)) + 3 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 2 + (-(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b1_r3 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 3 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 3 * t) (h3 : ((L - 1 * (6 * t - 1)) + 3 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 2 * t - 1 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 + 2 * t := by omega
      have h3' : ((L + -(7 * t - 1)) + 2 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t := X82_r2 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t := c82_r2 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .south) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 2 * b82 t, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 2 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ (L + (7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t := by omega
      have h3' : ((L + (7 * t - 1) - 2 * (6 * t - 1)) + 4 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 2 + (-(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b1_r4 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 4 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 4 * t) (h3 : ((L - 1 * (6 * t - 1)) + 4 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 3 * t - 1 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 + 3 * t := by omega
      have h3' : ((L + -(7 * t - 1)) + 3 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t := X82_r3 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t := c82_r3 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .south) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 3 * b82 t, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 3 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 2 := k82_r2 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + (7 * t - 1) - 2 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 2 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + (7 * t - 1) - 2 * (6 * t - 1)) + 5 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 2 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 2 ((L + (7 * t - 1) - 2 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 2 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 2 + (-(7) * (L + (7 * t - 1) - 2 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 2) (o := (L + (7 * t - 1) - 2 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b1_r5 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 1) (h1 : 5 * t - 1 ≤ (L - 1 * (6 * t - 1))) (h2 : (L - 1 * (6 * t - 1)) ≤ m82 t + 1 + 5 * t) (h3 : ((L - 1 * (6 * t - 1)) + 5 * t) % 2 = 1)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 4 * t - 1 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 + 4 * t := by omega
      have h3' : ((L + -(7 * t - 1)) + 4 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t := X82_r4 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t := c82_r4 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .south) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 4 * b82 t, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 4 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 3 := k82_r3 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega)
      have h1' : 0 ≤ (L + (7 * t - 1) - 3 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 3 * (6 * t - 1)) ≤ m82 t + 2 := by omega
      have h3' : ((L + (7 * t - 1) - 3 * (6 * t - 1))) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))))))))
      · have ho : o82 t L = (L - 1 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 3 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 1 ((L - 1 * (6 * t - 1))) = 6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 1 ((L - 1 * (6 * t - 1))) = -(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 1) (o := (L - 1 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 3 ((L + (7 * t - 1) - 3 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1 := X82_r0hi (t := t) (k := 3) (o := (L + (7 * t - 1) - 3 * (6 * t - 1))) ht (by omega) h2'
        have hc' : c82 t 3 ((L + (7 * t - 1) - 3 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2 := c82_r0hi (t := t) (k := 3) (o := (L + (7 * t - 1) - 3 * (6 * t - 1))) ht (by omega) h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 1 * (6 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 1 + (-(7) * (L - 1 * (6 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 1) (o := (L - 1 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1, 3 + (-(7) * (L + (7 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 3) (o := (L + (7 * t - 1) - 3 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b2_A {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : 0 ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1) (h3 : ((L - 2 * (6 * t - 1))) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + -(7 * t - 1)) + 5 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h2
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .south) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + (7 * t - 1)) = 3 := k82_r3 (t := t) (L := L + (7 * t - 1)) (by omega) (by omega)
      have h1' : t ≤ (L + (7 * t - 1) - 3 * (6 * t - 1)) := by omega
      have h2' : (L + (7 * t - 1) - 3 * (6 * t - 1)) ≤ t + m82 t := by omega
      have h3' : ((L + (7 * t - 1) - 3 * (6 * t - 1)) + t) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + (7 * t - 1)) = (L + (7 * t - 1) - 3 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h2
        have hx' : X82 t 3 ((L + (7 * t - 1) - 3 * (6 * t - 1))) = 6 * (L + (7 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 3) (o := (L + (7 * t - 1) - 3 * (6 * t - 1))) ht h1' h2'
        have hc' : c82 t 3 ((L + (7 * t - 1) - 3 * (6 * t - 1))) = -(7) * (L + (7 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 3) (o := (L + (7 * t - 1) - 3 * (6 * t - 1))) ht h1' h2'
        have hu : u34 (turn true .south) = (1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + (7 * t - 1)) = (6 * (L + (7 * t - 1) - 3 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 3 + (-(7) * (L + (7 * t - 1) - 3 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + (7 * t - 1)) (k := 3) (o := (L + (7 * t - 1) - 3 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega

theorem fam14_case_S_b2_eq {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : (L - 2 * (6 * t - 1)) = m82 t + 2)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 0 := k82_r0 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega)
      have h1' : 5 * t - 1 ≤ (L + -(7 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1)) ≤ m82 t + 1 + 5 * t := by omega
      have h3' : ((L + -(7 * t - 1)) + 5 * t) % 2 = 1 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3'))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 := X82_r0hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 := c82_r0hi (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht (by omega) (by omega)
        have hx' : X82 t 0 ((L + -(7 * t - 1))) = 6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t := X82_r5 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hc' : c82 t 0 ((L + -(7 * t - 1))) = -(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t := c82_r5 (t := t) (k := 0) (o := (L + -(7 * t - 1))) ht h1' h2'
        have hu : u34 (turn false .south) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1)) - 6 * m82 t - 1 - 5 * b82 t, 0 + (-(7) * (L + -(7 * t - 1)) + 7 * m82 t - 2 + 5 * a82 t)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 0) (o := (L + -(7 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega

theorem fam14_case_S_b2_r1 {t L : Int} {c : Bool}
    (ht : 4 ≤ t) (hk : k82 t L = 2) (h1 : t ≤ (L - 2 * (6 * t - 1))) (h2 : (L - 2 * (6 * t - 1)) ≤ m82 t + 1 + t) (h3 : ((L - 2 * (6 * t - 1)) + t) % 2 = 0)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, .south) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, .south) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 (succPQ (a82 t) (b82 t) (L, .south) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, .south) c).1 =
        addPoint (phi82 t L) (u34 (turn c .south)) := by
  have hmle : m82 t ≤ t - 3 := m82_le ht
  have hmge : 0 ≤ m82 t := m82_nonneg ht
  cases c with
    | false =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) false = (L + -(7 * t - 1), .west) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      have hk' : k82 t (L + -(7 * t - 1)) = 1 := k82_r1 (t := t) (L := L + -(7 * t - 1)) (by omega) (by omega) (by omega)
      have h1' : 0 ≤ (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by omega
      have h2' : (L + -(7 * t - 1) - 1 * (6 * t - 1)) ≤ m82 t + 1 := by omega
      have h3' : ((L + -(7 * t - 1) - 1 * (6 * t - 1))) % 2 = 0 := by omega
      refine ⟨?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hk' (And.intro h1' (And.intro h2' h3')))))))))
      · have ho : o82 t L = (L - 2 * (6 * t - 1)) := by simp [o82, hk, b82]
        have ho' : o82 t (L + -(7 * t - 1)) = (L + -(7 * t - 1) - 1 * (6 * t - 1)) := by simp [o82, hk', b82]
        have hx : X82 t 2 ((L - 2 * (6 * t - 1))) = 6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t := X82_r1 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hc : c82 t 2 ((L - 2 * (6 * t - 1))) = -(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t := c82_r1 (t := t) (k := 2) (o := (L - 2 * (6 * t - 1))) ht h1 h2
        have hx' : X82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = 6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1 := X82_le (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h2'
        have hc' : c82 t 1 ((L + -(7 * t - 1) - 1 * (6 * t - 1))) = -(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2 := c82_le (t := t) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) ht h2'
        have hu : u34 (turn false .south) = (-1, 0) := rfl
        have hp : phi82 t L = (6 * (L - 2 * (6 * t - 1)) - 6 * m82 t - 1 - b82 t, 2 + (-(7) * (L - 2 * (6 * t - 1)) + 7 * m82 t - 2 + a82 t)) := by
          rw [phi82_reduce (t := t) (L := L) (k := 2) (o := (L - 2 * (6 * t - 1))) hk ho, hx, hc]
        have hp' : phi82 t (L + -(7 * t - 1)) = (6 * (L + -(7 * t - 1) - 1 * (6 * t - 1)) - 6 * m82 t - 1, 1 + (-(7) * (L + -(7 * t - 1) - 1 * (6 * t - 1)) + 7 * m82 t - 2)) := by
          rw [phi82_reduce (t := t) (L := L + -(7 * t - 1)) (k := 1) (o := (L + -(7 * t - 1) - 1 * (6 * t - 1))) hk' ho', hx', hc']
        rw [hp, hp', hu]
        simp only [addPoint]
        apply Prod.ext <;> omega
    | true =>
      have hsuc : succPQ (a82 t) (b82 t) (L, .south) true = (L + (7 * t - 1), .east) := rfl
      rw [hsuc] at hleg ⊢
      simp only [cap82] at hleg
      exfalso
      omega



/-! ## 5. The step lemma (dispatch over the 56 class lemmas) -/

/-- **The step lemma.**  Every legal successor of a `pred82` state inside
the window `[0, cap82 t]` is again a `pred82` state, and the potential
advances by exactly the unit displacement of the new heading.  The proof
is an exhaustive disjoint dispatch over the 56 `fam14_case_<i>` lemmas. -/
theorem phi82_step {t L : Int} {d : Direction} {c : Bool}
    (ht : 4 ≤ t) (hs : pred82 t L d)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, d) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, d) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, d) c).1 (succPQ (a82 t) (b82 t) (L, d) c).2 ∧
      phi82 t (succPQ (a82 t) (b82 t) (L, d) c).1 =
        addPoint (phi82 t L) (u34 (turn c d)) := by
  rcases d with _ | _ | _ | _
  · -- heading north
    simp only [pred82] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b1_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1⟩
      exact fam14_case_N_b1_tm1 (t := t) (L := L) (c := c) ht hk h1 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b1_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b1_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b1_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b1_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b1_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b2_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b2_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b2_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b2_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b2_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b2_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b3_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_N_b3_B (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
  · -- heading east
    simp only [pred82] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b1_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b1_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b1_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b1_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b1_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b2_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b2_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b2_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b2_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b2_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b2_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b3_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_E_b3_B (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
  · -- heading south
    simp only [pred82] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b0_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b0_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b0_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b0_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b0_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b0_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b1_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b1_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b1_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b1_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b1_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b1_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b2_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1⟩
      exact fam14_case_S_b2_eq (t := t) (L := L) (c := c) ht hk h1 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_S_b2_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
  · -- heading west
    simp only [pred82] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b0_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b0_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b0_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b0_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b0_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b0_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b1_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b1_r1 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b1_r2 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b1_r3 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b1_r4 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b1_r5 (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg
    · rcases h with ⟨hk, h1, h2, h3⟩
      exact fam14_case_W_b2_A (t := t) (L := L) (c := c) ht hk h1 h2 h3 hleg



/-! ## 6. No drift at depth `cap82 t` and the main theorem -/

/-- **No drift at depth `cap82 t = a + 2b + m`** (`a = 7t-1`, `b = 6t-1`,
`m = 2*((t-1)/2) - 2`).  A period-drift word of drift `(b, -a)` whose level
never falls below `M - H` must satisfy `H >= cap82 t`. -/
theorem no_drift_of_depth_cap82 {t : Int} {P : Nat} {w : Nat → Bool}
    {M : Int} {n0 : Nat} {H : Int}
    (ht : 4 ≤ t) (hHle : H ≤ cap82 t)
    (hper : wordTrace w (n0 + P) =
      (addPoint (6*t-1, -(7*t-1)) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl (7*t-1) (6*t-1) (wordPos w n0) = M)
    (hmax : ∀ m, lvl (7*t-1) (6*t-1) (wordPos w m) ≤ M)
    (hmin : ∀ m, M - H ≤ lvl (7*t-1) (6*t-1) (wordPos w m)) : False := by
  have hminF : ∀ m, M - cap82 t ≤ lvl (7*t-1) (6*t-1) (wordPos w m) := by
    intro m
    have := hmin m
    omega
  have hleg : ∀ n,
      0 ≤ (sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 n).1 ∧
        (sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 n).1 ≤ cap82 t := by
    intro n
    have h1 := hminF (n0 + n)
    have h2 := hmax (n0 + n)
    dsimp [sigmaPQ]
    omega
  have hmem : ∀ n, pred82 t (sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 n).1
      (sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 n).2 := by
    intro n
    induction n with
    | zero =>
        have h0 : sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 0 = (cap82 t, .east) := by
          dsimp [sigmaPQ, Nat.add_zero]
          rw [hlev0, hdir0]
          exact Prod.ext (by omega) rfl
        rw [h0]
        show pred82 t (cap82 t) .east
        simp only [pred82, cap82]
        have hmge : 0 ≤ m82 t := m82_nonneg ht
        obtain ⟨z82, hm82⟩ := m82_even (t := t)
        have hk : k82 t (19 * t - 3 + m82 t) = 3 := by
          apply k82_r3
          · omega
          · omega
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hk, by omega, by omega, by omega⟩))))))))))))
    | succ n ih =>
        have hs := sigmaPQ_succ (7*t-1) (6*t-1) (cap82 t) w M n0 n
        have hstep := phi82_step (t := t) (L := (sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 n).1)
          (d := (sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 n).2) (c := w (n0 + n))
          ht ih (by dsimp only [a82, b82]; rw [← hs]; exact hleg (n + 1))
        rw [hs]
        exact hstep.1
  have hstep : ∀ n,
      phi82 t (sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 (n + 1)).1 =
        addPoint (phi82 t (sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 n).1)
          (subPoint (wordPos w (n0 + n + 1)) (wordPos w (n0 + n))) := by
    intro n
    have hs := sigmaPQ_succ (7*t-1) (6*t-1) (cap82 t) w M n0 n
    have hrec := phi82_step (t := t) (L := (sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 n).1)
      (d := (sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 n).2) (c := w (n0 + n))
      ht (hmem n) (by dsimp only [a82, b82]; rw [← hs]; exact hleg (n + 1))
    have hrec2 := hrec.2
    dsimp only [a82, b82] at hrec2
    rw [hs, hrec2]
    apply congrArg
      (fun z => addPoint (phi82 t (sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 n).1) z)
    have hpos : wordPos w (n0 + n + 1) =
        move (wordPos w (n0 + n))
          (turn (w (n0 + n)) ((wordTrace w (n0 + n)).2)) := rfl
    rw [hpos, subPoint_move_u]
    rfl
  have hposP : wordPos w (n0 + P) = addPoint (6*t-1, -(7*t-1)) (wordPos w n0) :=
    congrArg Prod.fst hper
  have hdirP : (wordTrace w (n0 + P)).2 = (wordTrace w n0).2 := by
    rw [hper]
  have hlvlv : lvl (7*t-1) (6*t-1) (6*t-1, -(7*t-1)) = 0 := by
    simp only [lvl]
    rw [Int.mul_neg, Int.mul_comm (7*t-1) (6*t-1)]
    omega
  have hperσ : sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 P =
      sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 0 := by
    apply Prod.ext
    · simp only [sigmaPQ, Nat.add_zero, hposP, hdirP, lvl_addPoint, hlvlv]
      omega
    · simp only [sigmaPQ, Nat.add_zero, hdirP]
  have hdrift : subPoint (wordPos w (n0 + P)) (wordPos w n0) = (6*t-1, -(7*t-1)) := by
    rw [hposP]
    apply Prod.ext <;> simp only [addPoint, subPoint] <;> omega
  exact no_drift_of_potential (n0 := n0)
    (σ := fun n => sigmaPQ (7*t-1) (6*t-1) (cap82 t) w M n0 n)
    (Φ := fun L _ => phi82 t L) (P := P) (w := w) (v := (6*t-1, -(7*t-1)))
    hperσ hdrift
    (by
      intro hh
      have := congrArg Prod.fst hh
      simp only [subPoint] at this
      omega)
    hstep

/-- **Exhaustive coverage of admissible offsets.**  The 56 class lemmas
`fam14_case_<i>` exactly close the legal-step relation: every legal successor
of a `pred82` state inside `[0, cap82 t]` is again a `pred82` state. -/
theorem caseI82_class_covers {t L : Int} {d : Direction} {c : Bool}
    (ht : 4 ≤ t) (hs : pred82 t L d)
    (hleg : 0 ≤ (succPQ (a82 t) (b82 t) (L, d) c).1 ∧
      (succPQ (a82 t) (b82 t) (L, d) c).1 ≤ cap82 t) :
    pred82 t (succPQ (a82 t) (b82 t) (L, d) c).1 (succPQ (a82 t) (b82 t) (L, d) c).2 :=
  (phi82_step ht hs hleg).1

/-- **FULL LINEAR EXCESS.**  `19t - 4 + 2*((t-1)/2) <= H`, i.e.
`a + 2b + E(t)` with `a = 7t-1`, `b = 6t-1` and `E(t) = 2*((t-1)/2) - 1`. -/
theorem caseI82_fam14_full_linear_excess {t : Int} {P : Nat} {w : Nat → Bool}
    (ht : 4 ≤ t)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (6*t-1, -(7*t-1)))
    {M : Int}
    (hMex : ∃ i, i < P ∧ lvl (7*t-1) (6*t-1) (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl (7*t-1) (6*t-1) (wordPos w j) ≤ M)
    {H : Int}
    (hH : ∀ m, M - H ≤ lvl (7*t-1) (6*t-1) (wordPos (repeatWord P w) m)) :
    19 * t - 4 + 2 * ((t - 1) / 2) ≤ H := by
  by_cases hlt : H < 19 * t - 4 + 2 * ((t - 1) / 2)
  · exfalso
    have hHle : H ≤ cap82 t := by
      unfold cap82 m82
      omega
    obtain ⟨n0, _, hlev0, hdir0, hmax⟩ :=
      top_phase_east_exists (a := 7*t-1) (b := 6*t-1) (P := P) (w := w) (M := M)
        (by omega) (by omega) h hdrift hMex hmaxP
    have hper := repeatWord_trace_period (P := P) (w := w) h.1 n0
    rw [hdrift] at hper
    exact no_drift_of_depth_cap82 (t := t) (P := P) (w := repeatWord P w)
      (M := M) (n0 := n0) (H := H) ht hHle hper hdir0 hlev0 hmax hH
  · omega

/-- **Base bound recovery.**  The sharp bound
`19t - 4 + 2*((t-1)/2) <= H` implies the pre-existing base bound
`a + 2b = 19t - 3 <= H`. -/
theorem caseI82_base_bound_recovers {t H : Int}
    (ht : 4 ≤ t) (hsharp : 19 * t - 4 + 2 * ((t - 1) / 2) ≤ H) :
    19 * t - 3 ≤ H := by
  have hdiv : 1 ≤ (t - 1) / 2 := (Int.le_ediv_iff_mul_le (by omega : (0:Int) < 2)).2 (by omega)
  omega

/-! ## 7. Non-vacuity witnesses (closed numerals, `decide` only) -/

/-- Non-vacuity at `t = 4`: the root `(cap82 4, east)` is in the predicate
and carries potential `(0,0)`. -/
theorem witness_root_4 :
    pred82 4 (cap82 4) .east ∧ phi82 4 (cap82 4) = (0, 0) :=
  ⟨by dsimp only [pred82, cap82]; decide, by dsimp only [phi82, cap82]; decide⟩

/-- Non-vacuity at `t = 5`: the root `(cap82 5, east)` is in the predicate
and carries potential `(0,0)`. -/
theorem witness_root_5 :
    pred82 5 (cap82 5) .east ∧ phi82 5 (cap82 5) = (0, 0) :=
  ⟨by dsimp only [pred82, cap82]; decide, by dsimp only [phi82, cap82]; decide⟩



end CaseI82

end LangtonsAnt

