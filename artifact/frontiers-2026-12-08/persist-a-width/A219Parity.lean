/-
  A219Parity: even-length / two-parity-state closed blocks for Langton's Ant persist-A.

  Pure Lean 4 kernel development: no Mathlib, no `sorry`, no `axiom`, no `native_decide`.
  It formalises the *combinatorial* skeleton of the round-219 model only; spatial
  (rank-order) feasibility of a block is deliberately not part of this file.

  MODEL (rounds 213-218, unchanged).  A closed block is four binary rows (E0,E1,O0,O1) of
  common length n.  The append map is

      A_i[k] = B_i[k] XOR (k % 2 == (i >= 2)),      pairing  i -> [3,2,0,1][i],

  and matching demands, for every pair (i,j) and colour b,

      #{k : B_i[k] = b} = #{k : A_j[k] = 1-b}.                                  (M)

  Round 219 refines (M) by the *starting parity state* sigma in {0,1}:

      A_i[k] = B_i[k] XOR ((k+sigma) % 2 == (i >= 2)).

  A row of a block of even length n = 2m is encoded by the two parity classes of its columns,
  `ev` (even columns) and `od` (odd columns), each a list of length m.  Then

      ones r  = #true in ev + #true in od,
      zeros r = #false in ev + #false in od,
      sgn r   = #true in od - #true in ev                 (Int, signed parity imbalance),

  and the two image rows occurring in (M) are

      eA r = (complement of ev, od)     (E-type image: the flip sits on even columns),
      oA r = (ev, complement of od)     (O-type image: the flip sits on odd columns).

  RESULTS
   * `linear_of_matched`, `matched_of_linear`: for even length, (M) is equivalent to the four
     linear equations  s3 = ones(E0)-m, s2 = ones(E1)-m, s0 = m-ones(O0), s1 = m-ones(O1).
   * `defect_E_of_matched`, `defect_O_of_matched`: the flow defect of a matched block is
         d = (s2+s3, -(s0+s1)).
   * `matched_comp`, `defect_comp_E`, `defect_comp_O`: the matched system is closed under bit
     complement and complementation negates the defect.
   * `matched_app`, `defect_app_E`, `defect_app_O`: concatenating matched even blocks gives a
     matched block and the defect is additive -- the closed-block transition system of a
     fixed parity state.
   * `parity_dichotomy`, `parity_dichotomy_defect`, `both_states_force_constant_flow`: a block
     matched in BOTH starting parity states has all signed imbalances zero and every row
     exactly m black cells, hence flow defect (0,0).  So every block with a nonzero defect
     closes in exactly one parity state.
   * Kernel-checked witnesses: the length-2 block `A2` (defect (-2,0)) and the length-6 block
     `C6` (defect (+2,0)) are matched at sigma=0 and NOT at sigma=1, and `A2++C6` is a matched
     length-8 block with defect (0,0).  `B2`,`D6` do the same at slope 0 with defects
     (0,-2),(0,+2).  Hence no linear functional is strictly positive on all nonzero even-block
     defects of a fixed slope and parity state (`even_cone_not_pointed`): the one-sided cone
     conjecture is false even when odd lengths are excluded.

  COMPUTATIONAL COMPANION (`a219_parity_probe.py`, exact rational arithmetic, round-213/215
  semantics reused verbatim): at sigma=0 both `A2` and `C6` are spatially feasible with all
  cycle times nonzero and common slope 1, and `A2+C6` is spatially feasible with constant flow
  and an F-invariant cut at k=2; the minimal even total length is 8, since no positive defect
  exists for n=2,4 and the first positive defects appear at n=6.  Spatial feasibility is not
  claimed or proved here.
-/

namespace A219

/-! ### 1. Counting core -/

/-- Number of `true` entries of a boolean list. -/
def cnt : List Bool → Nat
  | [] => 0
  | b :: t => (if b then 1 else 0) + cnt t

theorem cnt_le_length : ∀ l : List Bool, cnt l ≤ l.length
  | [] => Nat.zero_le 0
  | b :: t => by
      have ih := cnt_le_length t
      cases b <;> simp [cnt] <;> omega

theorem cnt_append : ∀ l₁ l₂ : List Bool, cnt (l₁ ++ l₂) = cnt l₁ + cnt l₂
  | [], l₂ => by simp [cnt]
  | b :: t, l₂ => by
      have ih := cnt_append t l₂
      cases b <;> simp [cnt, ih] <;> omega

/-- Complementing a boolean list turns black into white. -/
theorem cnt_map_not : ∀ l : List Bool, cnt (l.map not) = l.length - cnt l
  | [] => rfl
  | b :: t => by
      have ih := cnt_map_not t
      have hle := cnt_le_length t
      cases b <;> simp [cnt, ih] <;> omega

theorem map_not_map_not (l : List Bool) : (l.map not).map not = l := by
  induction l with
  | nil => rfl
  | cons b t ih => cases b <;> simp [ih]

/-- White count of a list, as an integer (avoids natural-number subtraction). -/
def wcntI (l : List Bool) : Int := (l.length : Int) - (cnt l : Int)

theorem cnt_add_wcntI : ∀ l : List Bool, (cnt l : Int) + wcntI l = (l.length : Int)
  | [] => rfl
  | b :: t => by
      have ih := cnt_add_wcntI t
      cases b <;> simp [cnt, wcntI] <;> omega

theorem wcntI_map_not : ∀ l : List Bool, wcntI (l.map not) = (cnt l : Int)
  | [] => rfl
  | b :: t => by
      have ih := wcntI_map_not t
      have htt := cnt_add_wcntI (t.map not)
      cases b <;> simp [cnt, wcntI] at ih htt ⊢ <;> omega

theorem wcntI_append (l₁ l₂ : List Bool) : wcntI (l₁ ++ l₂) = wcntI l₁ + wcntI l₂ := by
  simp only [wcntI, cnt_append, List.length_append]
  omega

/-- The count of white cells is the count of `true` after complementing. -/
theorem cnt_map_not_int (l : List Bool) : (cnt (l.map not) : Int) = wcntI l := by
  have h := wcntI_map_not (l.map not)
  rw [map_not_map_not] at h
  exact h.symm

/-! ### 2. Rows and their two parity classes -/

/-- A block row of even length, split into its even-column and odd-column halves. -/
structure Row where
  ev : List Bool
  od : List Bool
  deriving DecidableEq, Repr

namespace Row

/-- Number of black cells. -/
def ones (r : Row) : Int := (cnt r.ev : Int) + (cnt r.od : Int)

/-- Number of white cells. -/
def zeros (r : Row) : Int := wcntI r.ev + wcntI r.od

/-- Signed parity imbalance: black cells in odd columns minus black cells in even columns. -/
def sgn (r : Row) : Int := (cnt r.od : Int) - (cnt r.ev : Int)

/-- Bit complement of a row. -/
def comp (r : Row) : Row := ⟨r.ev.map not, r.od.map not⟩

/-- E-type image row: the flip sits on the even columns. -/
def eA (r : Row) : Row := ⟨r.ev.map not, r.od⟩

/-- O-type image row: the flip sits on the odd columns. -/
def oA (r : Row) : Row := ⟨r.ev, r.od.map not⟩

/-- Concatenation of two rows in the same parity state. -/
def app (r s : Row) : Row := ⟨r.ev ++ s.ev, r.od ++ s.od⟩

theorem ones_app (r s : Row) : (r.app s).ones = r.ones + s.ones := by
  simp only [ones, app, cnt_append]
  omega

theorem zeros_app (r s : Row) : (r.app s).zeros = r.zeros + s.zeros := by
  simp only [zeros, app, wcntI_append]
  omega

theorem sgn_app (r s : Row) : (r.app s).sgn = r.sgn + s.sgn := by
  simp only [sgn, app, cnt_append]
  omega

/-- Black plus white is the total number of cells. -/
theorem ones_add_zeros (r : Row) (h : r.od.length = r.ev.length) :
    r.ones + r.zeros = 2 * (r.ev.length : Int) := by
  have h1 := cnt_add_wcntI r.ev
  have h2 := cnt_add_wcntI r.od
  have hc : ((r.od.length : Int)) = ((r.ev.length : Int)) := by simp [h]
  simp only [ones, zeros]
  omega

theorem zeros_oA (r : Row) (_h : r.od.length = r.ev.length) :
    (r.oA).zeros = (r.ev.length : Int) + r.sgn := by
  have hev := cnt_add_wcntI r.ev
  have hc := wcntI_map_not r.od
  show wcntI r.ev + wcntI (r.od.map not)
      = (r.ev.length : Int) + ((cnt r.od : Int) - (cnt r.ev : Int))
  rw [hc]
  omega

theorem zeros_eA (r : Row) (h : r.od.length = r.ev.length) :
    (r.eA).zeros = (r.ev.length : Int) - r.sgn := by
  have hod := cnt_add_wcntI r.od
  have hc := wcntI_map_not r.ev
  have hl : ((r.od.length : Int)) = (r.ev.length : Int) := by simp [h]
  show wcntI (r.ev.map not) + wcntI r.od
      = (r.ev.length : Int) - ((cnt r.od : Int) - (cnt r.ev : Int))
  rw [hc]
  omega

theorem ones_comp (r : Row) : (r.comp).ones = r.zeros := by
  have h1 := cnt_map_not_int r.ev
  have h2 := cnt_map_not_int r.od
  simp only [ones, zeros, comp, h1, h2]

theorem zeros_comp (r : Row) : (r.comp).zeros = r.ones := by
  have h1 := wcntI_map_not r.ev
  have h2 := wcntI_map_not r.od
  simp only [zeros, ones, comp, h1, h2]

theorem sgn_comp (r : Row) (h : r.od.length = r.ev.length) :
    (r.comp).sgn = -r.sgn := by
  have h1 := cnt_map_not_int r.ev
  have h2 := cnt_map_not_int r.od
  have hev := cnt_add_wcntI r.ev
  have hod := cnt_add_wcntI r.od
  have hl : ((r.od.length : Int)) = ((r.ev.length : Int)) := by simp [h]
  simp only [sgn, comp, h1, h2]
  omega

theorem oA_comp (r : Row) : (r.comp).oA = r.eA := by
  simp only [oA, eA, comp, map_not_map_not]

theorem eA_comp (r : Row) : (r.comp).eA = r.oA := by
  simp only [oA, eA, comp, map_not_map_not]

end Row

open Row

/-! ### 3. Matching: raw counting form and linear form -/

/-- A row whose two parity classes both have length `M`. -/
def Width (M : Int) (r : Row) : Prop :=
  (r.ev.length : Int) = M ∧ (r.od.length : Int) = M

instance instDecidableWidth (M : Int) (r : Row) : Decidable (Width M r) := by
  unfold Width
  infer_instance

theorem Width_ok {M : Int} {r : Row} (h : Width M r) : r.od.length = r.ev.length := by
  obtain ⟨a, b⟩ := h
  omega

theorem Width_comp {M : Int} {r : Row} (h : Width M r) : Width M (r.comp) := by
  obtain ⟨a, b⟩ := h
  refine ⟨?_, ?_⟩ <;> simp only [comp, List.length_map]
  · exact a
  · exact b

theorem Width_app {M₁ M₂ : Int} {r s : Row} (hr : Width M₁ r) (hs : Width M₂ s) :
    Width (M₁ + M₂) (r.app s) := by
  obtain ⟨a, b⟩ := hr
  obtain ⟨c, d⟩ := hs
  refine ⟨?_, ?_⟩ <;> simp only [app, List.length_append]
  · omega
  · omega

/-- Raw matching condition (M): the count equations for the colour `b = 1` in each of the four
pairs.  The `b = 0` equations are the complements and follow from black plus white. -/
def RawMatch (M : Int) (B0 B1 B2 B3 : Row) : Prop :=
  Width M B0 ∧ Width M B1 ∧ Width M B2 ∧ Width M B3 ∧
  B0.ones = (B3.oA).zeros ∧ B1.ones = (B2.oA).zeros ∧
  B2.ones = (B0.eA).zeros ∧ B3.ones = (B1.eA).zeros

/-- Linear form of the matching condition, used by round 219. -/
def MatchAt (M : Int) (B0 B1 B2 B3 : Row) : Prop :=
  Width M B0 ∧ Width M B1 ∧ Width M B2 ∧ Width M B3 ∧
  B0.ones = M + B3.sgn ∧ B1.ones = M + B2.sgn ∧
  B2.ones = M - B0.sgn ∧ B3.ones = M - B1.sgn

instance instDecidableMatchAt (M : Int) (B0 B1 B2 B3 : Row) :
    Decidable (MatchAt M B0 B1 B2 B3) := by
  unfold MatchAt
  infer_instance

theorem linear_of_matched {M : Int} {B0 B1 B2 B3 : Row}
    (h : RawMatch M B0 B1 B2 B3) : MatchAt M B0 B1 B2 B3 := by
  obtain ⟨w0, w1, w2, w3, e0, e1, e2, e3⟩ := h
  have m0 := zeros_oA B3 (Width_ok w3)
  have m1 := zeros_oA B2 (Width_ok w2)
  have m2 := zeros_eA B0 (Width_ok w0)
  have m3 := zeros_eA B1 (Width_ok w1)
  refine ⟨w0, w1, w2, w3, ?_, ?_, ?_, ?_⟩
  · rw [e0, m0, w3.1]
  · rw [e1, m1, w2.1]
  · rw [e2, m2, w0.1]
  · rw [e3, m3, w1.1]

theorem matched_of_linear {M : Int} {B0 B1 B2 B3 : Row}
    (h : MatchAt M B0 B1 B2 B3) : RawMatch M B0 B1 B2 B3 := by
  obtain ⟨w0, w1, w2, w3, e0, e1, e2, e3⟩ := h
  have m0 := zeros_oA B3 (Width_ok w3)
  have m1 := zeros_oA B2 (Width_ok w2)
  have m2 := zeros_eA B0 (Width_ok w0)
  have m3 := zeros_eA B1 (Width_ok w1)
  refine ⟨w0, w1, w2, w3, ?_, ?_, ?_, ?_⟩
  · rw [e0, ← w3.1, ← m0]
  · rw [e1, ← w2.1, ← m1]
  · rw [e2, ← w0.1, ← m2]
  · rw [e3, ← w1.1, ← m3]

/-! ### 4. The E/O flow defect -/

/-- E-side flow defect: black cells in the two E rows minus the row length. -/
def defectE (M : Int) (B0 B1 : Row) : Int := B0.ones + B1.ones - 2 * M

/-- O-side flow defect. -/
def defectO (M : Int) (B2 B3 : Row) : Int := B2.ones + B3.ones - 2 * M

theorem defect_E_of_matched {M : Int} {B0 B1 B2 B3 : Row}
    (h : MatchAt M B0 B1 B2 B3) : defectE M B0 B1 = B2.sgn + B3.sgn := by
  obtain ⟨_, _, _, _, e0, e1, _, _⟩ := h
  simp only [defectE]
  omega

theorem defect_O_of_matched {M : Int} {B0 B1 B2 B3 : Row}
    (h : MatchAt M B0 B1 B2 B3) : defectO M B2 B3 = -(B0.sgn + B1.sgn) := by
  obtain ⟨_, _, _, _, _, _, e2, e3⟩ := h
  simp only [defectO]
  omega

/-! ### 5. Complement symmetry: the matched system is centrally symmetric in the defect -/

theorem matched_comp {M : Int} {B0 B1 B2 B3 : Row}
    (h : MatchAt M B0 B1 B2 B3) : MatchAt M (B0.comp) (B1.comp) (B2.comp) (B3.comp) := by
  obtain ⟨w0, w1, w2, w3, e0, e1, e2, e3⟩ := h
  refine ⟨Width_comp w0, Width_comp w1, Width_comp w2, Width_comp w3, ?_, ?_, ?_, ?_⟩
  · rw [ones_comp, sgn_comp B3 (Width_ok w3)]
    have h0 := ones_add_zeros B0 (Width_ok w0)
    have h3 := ones_add_zeros B3 (Width_ok w3)
    obtain ⟨a0, b0⟩ := w0
    obtain ⟨a3, b3⟩ := w3
    omega
  · rw [ones_comp, sgn_comp B2 (Width_ok w2)]
    have h1 := ones_add_zeros B1 (Width_ok w1)
    have h2 := ones_add_zeros B2 (Width_ok w2)
    obtain ⟨a1, b1⟩ := w1
    obtain ⟨a2, b2⟩ := w2
    omega
  · rw [ones_comp, sgn_comp B0 (Width_ok w0)]
    have h0 := ones_add_zeros B0 (Width_ok w0)
    have h2 := ones_add_zeros B2 (Width_ok w2)
    obtain ⟨a0, b0⟩ := w0
    obtain ⟨a2, b2⟩ := w2
    omega
  · rw [ones_comp, sgn_comp B1 (Width_ok w1)]
    have h1 := ones_add_zeros B1 (Width_ok w1)
    have h3 := ones_add_zeros B3 (Width_ok w3)
    obtain ⟨a1, b1⟩ := w1
    obtain ⟨a3, b3⟩ := w3
    omega

theorem defect_comp_E {M : Int} {B0 B1 B2 B3 : Row}
    (h : MatchAt M B0 B1 B2 B3) : defectE M (B0.comp) (B1.comp) = -defectE M B0 B1 := by
  obtain ⟨w0, w1, _, _, _, _, _, _⟩ := h
  have z0 := ones_add_zeros B0 (Width_ok w0)
  have z1 := ones_add_zeros B1 (Width_ok w1)
  obtain ⟨a0, b0⟩ := w0
  obtain ⟨a1, b1⟩ := w1
  simp only [defectE, ones_comp]
  omega

theorem defect_comp_O {M : Int} {B0 B1 B2 B3 : Row}
    (h : MatchAt M B0 B1 B2 B3) : defectO M (B2.comp) (B3.comp) = -defectO M B2 B3 := by
  obtain ⟨_, _, w2, w3, _, _, _, _⟩ := h
  have z2 := ones_add_zeros B2 (Width_ok w2)
  have z3 := ones_add_zeros B3 (Width_ok w3)
  obtain ⟨a2, b2⟩ := w2
  obtain ⟨a3, b3⟩ := w3
  simp only [defectO, ones_comp]
  omega

/-! ### 6. Concatenation: the closed-block transition system of one parity state -/

theorem matched_app {M₁ M₂ : Int} {B0 B1 B2 B3 C0 C1 C2 C3 : Row}
    (h : MatchAt M₁ B0 B1 B2 B3) (k : MatchAt M₂ C0 C1 C2 C3) :
    MatchAt (M₁ + M₂) (B0.app C0) (B1.app C1) (B2.app C2) (B3.app C3) := by
  obtain ⟨w0, w1, w2, w3, e0, e1, e2, e3⟩ := h
  obtain ⟨v0, v1, v2, v3, f0, f1, f2, f3⟩ := k
  refine ⟨Width_app w0 v0, Width_app w1 v1, Width_app w2 v2, Width_app w3 v3,
    ?_, ?_, ?_, ?_⟩ <;>
    simp only [ones_app, sgn_app] <;> omega

theorem defect_app_E {M₁ M₂ : Int} {B0 B1 B2 B3 C0 C1 C2 C3 : Row}
    (h : MatchAt M₁ B0 B1 B2 B3) (k : MatchAt M₂ C0 C1 C2 C3) :
    defectE (M₁ + M₂) (B0.app C0) (B1.app C1) = defectE M₁ B0 B1 + defectE M₂ C0 C1 := by
  have hc := matched_app h k
  rw [defect_E_of_matched hc, defect_E_of_matched h, defect_E_of_matched k]
  simp only [sgn_app]
  omega

theorem defect_app_O {M₁ M₂ : Int} {B0 B1 B2 B3 C0 C1 C2 C3 : Row}
    (h : MatchAt M₁ B0 B1 B2 B3) (k : MatchAt M₂ C0 C1 C2 C3) :
    defectO (M₁ + M₂) (B2.app C2) (B3.app C3) = defectO M₁ B2 B3 + defectO M₂ C2 C3 := by
  have hc := matched_app h k
  rw [defect_O_of_matched hc, defect_O_of_matched h, defect_O_of_matched k]
  simp only [sgn_app]
  omega

/-! ### 7. The parity dichotomy

`MatchAtShift` is the sigma = 1 matching condition: shifting the block by one column flips the
sign of every signed parity imbalance and changes nothing else.  A block matched in both states
must therefore be perfectly balanced, so it cannot carry a nonzero flow defect. -/

/-- Raw matching condition (M) in the second parity state.  With sigma = 1 the append mask
sits on the opposite column class, so the E-type image row is `oA` and the O-type image row is
`eA`; the four pairs are otherwise unchanged. -/
def RawMatchShift (M : Int) (B0 B1 B2 B3 : Row) : Prop :=
  Width M B0 ∧ Width M B1 ∧ Width M B2 ∧ Width M B3 ∧
  B0.ones = (B3.eA).zeros ∧ B1.ones = (B2.eA).zeros ∧
  B2.ones = (B0.oA).zeros ∧ B3.ones = (B1.oA).zeros

/-- Matching condition in the second starting parity state (sigma = 1). -/
def MatchAtShift (M : Int) (B0 B1 B2 B3 : Row) : Prop :=
  Width M B0 ∧ Width M B1 ∧ Width M B2 ∧ Width M B3 ∧
  B0.ones = M - B3.sgn ∧ B1.ones = M - B2.sgn ∧
  B2.ones = M + B0.sgn ∧ B3.ones = M + B1.sgn

theorem linear_of_matched_shift {M : Int} {B0 B1 B2 B3 : Row}
    (h : RawMatchShift M B0 B1 B2 B3) : MatchAtShift M B0 B1 B2 B3 := by
  obtain ⟨w0, w1, w2, w3, e0, e1, e2, e3⟩ := h
  have m0 := zeros_eA B3 (Width_ok w3)
  have m1 := zeros_eA B2 (Width_ok w2)
  have m2 := zeros_oA B0 (Width_ok w0)
  have m3 := zeros_oA B1 (Width_ok w1)
  refine ⟨w0, w1, w2, w3, ?_, ?_, ?_, ?_⟩
  · rw [e0, m0, w3.1]
  · rw [e1, m1, w2.1]
  · rw [e2, m2, w0.1]
  · rw [e3, m3, w1.1]

theorem matched_of_linear_shift {M : Int} {B0 B1 B2 B3 : Row}
    (h : MatchAtShift M B0 B1 B2 B3) : RawMatchShift M B0 B1 B2 B3 := by
  obtain ⟨w0, w1, w2, w3, e0, e1, e2, e3⟩ := h
  have m0 := zeros_eA B3 (Width_ok w3)
  have m1 := zeros_eA B2 (Width_ok w2)
  have m2 := zeros_oA B0 (Width_ok w0)
  have m3 := zeros_oA B1 (Width_ok w1)
  refine ⟨w0, w1, w2, w3, ?_, ?_, ?_, ?_⟩
  · rw [e0, ← w3.1, ← m0]
  · rw [e1, ← w2.1, ← m1]
  · rw [e2, ← w0.1, ← m2]
  · rw [e3, ← w1.1, ← m3]

instance instDecidableMatchAtShift (M : Int) (B0 B1 B2 B3 : Row) :
    Decidable (MatchAtShift M B0 B1 B2 B3) := by
  unfold MatchAtShift
  infer_instance

/-- A block matched in both parity states has every signed imbalance zero and every row exactly
`M` black cells. -/
theorem parity_dichotomy {M : Int} {B0 B1 B2 B3 : Row}
    (h : MatchAt M B0 B1 B2 B3) (h' : MatchAtShift M B0 B1 B2 B3) :
    B0.sgn = 0 ∧ B1.sgn = 0 ∧ B2.sgn = 0 ∧ B3.sgn = 0 ∧
    B0.ones = M ∧ B1.ones = M ∧ B2.ones = M ∧ B3.ones = M := by
  obtain ⟨_, _, _, _, e0, e1, e2, e3⟩ := h
  obtain ⟨_, _, _, _, f0, f1, f2, f3⟩ := h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Only blocks of zero flow defect are admissible in both starting parity states. -/
theorem parity_dichotomy_defect {M : Int} {B0 B1 B2 B3 : Row}
    (h : MatchAt M B0 B1 B2 B3) (h' : MatchAtShift M B0 B1 B2 B3) :
    defectE M B0 B1 = 0 ∧ defectO M B2 B3 = 0 := by
  obtain ⟨s0, s1, s2, s3, _, _, _, _⟩ := parity_dichotomy h h'
  have he := defect_E_of_matched h
  have ho := defect_O_of_matched h
  refine ⟨?_, ?_⟩ <;> simp only [defectE, defectO] at * <;> omega

/-- A block matched in both parity states has constant flow. -/
theorem both_states_force_constant_flow {M : Int} {B0 B1 B2 B3 : Row}
    (h : MatchAt M B0 B1 B2 B3) (h' : MatchAtShift M B0 B1 B2 B3) :
    B0.ones + B1.ones = 2 * M ∧ B2.ones + B3.ones = 2 * M := by
  obtain ⟨_, _, _, _, o0, o1, o2, o3⟩ := parity_dichotomy h h'
  exact ⟨by omega, by omega⟩

/-! ### 8. Kernel-checked witnesses -/

/-- Length-2 block `E0 = E1 = 00`, `O0 = O1 = 10`; defect (-2,0), common slope 1. -/
def A2 : Row × Row × Row × Row :=
  (⟨[false], [false]⟩, ⟨[false], [false]⟩, ⟨[true], [false]⟩, ⟨[true], [false]⟩)

/-- Length-2 block `E0 = E1 = 01`, `O0 = O1 = 00`; defect (0,-2), common slope 0. -/
def B2 : Row × Row × Row × Row :=
  (⟨[false], [true]⟩, ⟨[false], [true]⟩, ⟨[false], [false]⟩, ⟨[false], [false]⟩)

/-- Length-6 block `001111 / 011110 / 011100 / 110100`; defect (+2,0), common slope 1. -/
def C6 : Row × Row × Row × Row :=
  (⟨[false, true, true], [false, true, true]⟩,
   ⟨[false, true, true], [true, true, false]⟩,
   ⟨[false, true, false], [true, true, false]⟩,
   ⟨[true, false, false], [true, true, false]⟩)

/-- Length-6 block `001011 / 001011 / 011011 / 110110`; defect (0,+2), common slope 0. -/
def D6 : Row × Row × Row × Row :=
  (⟨[false, true, true], [false, false, true]⟩,
   ⟨[false, true, true], [false, false, true]⟩,
   ⟨[false, true, true], [true, false, true]⟩,
   ⟨[true, false, true], [true, true, false]⟩)

theorem A2_matched : MatchAt 1 A2.1 A2.2.1 A2.2.2.1 A2.2.2.2 := by decide

theorem C6_matched : MatchAt 3 C6.1 C6.2.1 C6.2.2.1 C6.2.2.2 := by decide

theorem B2_matched : MatchAt 1 B2.1 B2.2.1 B2.2.2.1 B2.2.2.2 := by decide

theorem D6_matched : MatchAt 3 D6.1 D6.2.1 D6.2.2.1 D6.2.2.2 := by decide

/-- The two slope-1 witnesses carry opposite defects. -/
theorem A2_defect : defectE 1 A2.1 A2.2.1 = -2 ∧ defectO 1 A2.2.2.1 A2.2.2.2 = 0 := by
  decide

theorem C6_defect : defectE 3 C6.1 C6.2.1 = 2 ∧ defectO 3 C6.2.2.1 C6.2.2.2 = 0 := by
  decide

/-- The two slope-0 witnesses carry opposite defects. -/
theorem B2_defect : defectE 1 B2.1 B2.2.1 = 0 ∧ defectO 1 B2.2.2.1 B2.2.2.2 = -2 := by
  decide

theorem D6_defect : defectE 3 D6.1 D6.2.1 = 0 ∧ defectO 3 D6.2.2.1 D6.2.2.2 = 2 := by
  decide

/-- A positive-defect block is *not* matched in the second parity state: the defect really does
select a parity state (parity dichotomy, contrapositive instance). -/
theorem C6_not_matched_shift : ¬ MatchAtShift 3 C6.1 C6.2.1 C6.2.2.1 C6.2.2.2 := by decide

theorem A2_not_matched_shift : ¬ MatchAtShift 1 A2.1 A2.2.1 A2.2.2.1 A2.2.2.2 := by decide

/-- The cancelled composition: `A2` followed by `C6` is matched with zero defect.  This is the
even-length, fixed-parity-state destruction of the one-sided cone conjecture. -/
theorem A2C6_matched :
    MatchAt 4 (A2.1.app C6.1) (A2.2.1.app C6.2.1) (A2.2.2.1.app C6.2.2.1)
      (A2.2.2.2.app C6.2.2.2) :=
  matched_app A2_matched C6_matched

theorem A2C6_defect :
    defectE 4 (A2.1.app C6.1) (A2.2.1.app C6.2.1) = 0 ∧
    defectO 4 (A2.2.2.1.app C6.2.2.1) (A2.2.2.2.app C6.2.2.2) = 0 := by
  have e := defect_app_E A2_matched C6_matched
  have o := defect_app_O A2_matched C6_matched
  obtain ⟨a1, a2⟩ := A2_defect
  obtain ⟨c1, c2⟩ := C6_defect
  have h4 : ((1 : Int) + 3) = 4 := by decide
  rw [h4] at e o
  exact ⟨by rw [e, a1, c1]; omega, by rw [o, a2, c2]; omega⟩

theorem B2D6_matched :
    MatchAt 4 (B2.1.app D6.1) (B2.2.1.app D6.2.1) (B2.2.2.1.app D6.2.2.1)
      (B2.2.2.2.app D6.2.2.2) :=
  matched_app B2_matched D6_matched

/-- A linear functional cannot be strictly positive on both a value and its negative. -/
theorem no_separating_functional (x : Int) : ¬ (0 < x ∧ 0 < -x) := by omega

/-- No linear functional in the defect plane is strictly positive on all nonzero even-block
defects of one fixed slope and parity state: it would have to be positive on (2,0) and on
(-2,0) simultaneously. -/
theorem even_cone_not_pointed :
    ¬ ∃ a b : Int, (0 < a * defectE 3 C6.1 C6.2.1 + b * defectO 3 C6.2.2.1 C6.2.2.2 ∧
                    0 < a * defectE 1 A2.1 A2.2.1 + b * defectO 1 A2.2.2.1 A2.2.2.2) := by
  rintro ⟨a, b, hc, ha⟩
  obtain ⟨c1, c2⟩ := C6_defect
  obtain ⟨a1, a2⟩ := A2_defect
  rw [c1, c2] at hc
  rw [a1, a2] at ha
  simp only [Int.mul_zero, Int.add_zero] at hc ha
  have hneg : a * (-(2 : Int)) = -(a * 2) := by simp only [Int.mul_neg]
  rw [hneg] at ha
  exact no_separating_functional (a * 2) ⟨hc, ha⟩

/-- Complementation negates the defect of the witness composition, the central symmetry of the
matched system. -/
theorem A2C6_comp_defect :
    defectE 4 ((A2.1.app C6.1).comp) ((A2.2.1.app C6.2.1).comp) = 0 := by
  rw [defect_comp_E A2C6_matched]
  obtain ⟨e, _⟩ := A2C6_defect
  omega

end A219

/-! ### Axiom audit -/

#print axioms A219.cnt_append
#print axioms A219.cnt_map_not
#print axioms A219.linear_of_matched
#print axioms A219.matched_of_linear
#print axioms A219.defect_E_of_matched
#print axioms A219.defect_O_of_matched
#print axioms A219.matched_comp
#print axioms A219.defect_comp_E
#print axioms A219.defect_comp_O
#print axioms A219.matched_app
#print axioms A219.defect_app_E
#print axioms A219.defect_app_O
#print axioms A219.linear_of_matched_shift
#print axioms A219.matched_of_linear_shift
#print axioms A219.parity_dichotomy
#print axioms A219.parity_dichotomy_defect
#print axioms A219.both_states_force_constant_flow
#print axioms A219.A2_matched
#print axioms A219.C6_matched
#print axioms A219.B2_matched
#print axioms A219.D6_matched
#print axioms A219.A2_defect
#print axioms A219.C6_defect
#print axioms A219.B2_defect
#print axioms A219.D6_defect
#print axioms A219.C6_not_matched_shift
#print axioms A219.A2_not_matched_shift
#print axioms A219.A2C6_matched
#print axioms A219.A2C6_defect
#print axioms A219.B2D6_matched
#print axioms A219.even_cone_not_pointed
#print axioms A219.A2C6_comp_defect
