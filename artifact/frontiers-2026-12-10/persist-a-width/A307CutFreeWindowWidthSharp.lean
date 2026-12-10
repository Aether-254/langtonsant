import A296CutFreeSurvivorType

/-!
  A307CutFreeWindowWidthSharp — Front A, round 35, lane P2 (single owned file).

  THE SHARPNESS OF THE WINDOW-8 LOCALITY THEOREM for the `n = 5` cut-free
  census under the uniform transport `a296_toBlock` (interleave even/odd columns
  into one row, replicate the row four times).

  Round 34's A304b proved that `a296_cutFreeBelowDec 5` depends only on the
  first 8 bits of the word (the width-8 prefix window): the decision collapses
  to "no width-2 forbidden pattern on bits 0..3 and no width-4 forbidden
  pattern on bits 0..7".  What A304b did NOT do is prove that 8 is the MINIMAL
  such window — the missing LOWER bound on any locality argument.  This file
  supplies exactly that gap.

  WHAT IS PROVED (pure Lean 4 kernel; 0 `sorry`, 0 custom `axiom`,
  0 `native_decide`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`,
  0 `Classical.choice`):

  (1) THE WINDOW-8 UPPER BOUND, re-derived locally (A304b's olean is absent, so
      its two-pattern equivalence is re-proved here under the `a307` prefix):
      `a307_cutFree_eq_prefix8` proves, for EVERY `L` (not just `L ≥ 8`),

          a307_cutFree w = a307_acceptPrefix (w.toList.take 8),

      i.e. the cut-free decision is a function of the first 8 bits only.  Its
      direct corollary `a307_cutFree_eq_of_prefix8_eq` proves: two words (of
      any lengths) whose first 8 bits agree have the same cut-free decision.
      This is the positive locality direction (window 8 SUFFICES).

  (2) THE WINDOW-7 LOWER BOUND (the core of this round).  `a307_width_seven_not_enough_L8`
      gives two explicit length-8 words

          w1 = 11110000   (bit 7 = 0),     w2 = 11110001   (bit 7 = 1),

      which agree on their first 7 bits but differ in cut-freeness: `w1` is
      NOT cut-free (its width-4 pattern `cnt [b0,b2,b4,b6] = 2 ∧ cnt [b1,b3,b5,b7] = 2`
      is satisfied), while `w2` IS cut-free (its odd half has 3 black cells).
      Hence 7 bits are NOT enough to determine cut-freeness.  The same witness
      is lifted to `L = 10` (`a307_width_seven_not_enough_L10`).

  (3) THE HEADLINE CONJUNCTION `a307_window_eight_sharp`:
      width 7 is INSUFFICIENT (explicit witness) AND width 8 is SUFFICIENT
      (for all words).  Together these say the minimal window length is 8.

  (4) EXPLICIT NONEMPTY WITNESSES.  `a307_w2_cutFree` is a positive cut-free
      example (`11110001`); `a307_w1_not_cutFree` is a negative example
      (`11110000`).  Nothing here is vacuous.

  TRUST BOUNDARY.  Everything is closed-block combinatorics over the uniform
  transport `a296_toBlock`; no trajectory assertion about the ant is made.  The
  forbidden patterns are anchored at the word start (bits 0..3 and 0..7), so
  this is a statement about PREFIX windows of finite words, NOT a two-sided
  (bi-infinite) subshift.

  TIER: KERNEL.  Every `theorem` below is printed; `#print axioms` reports at
  most `[propext, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`, no
  `Classical.choice`, no `Lean.trustCompiler`).
-/

namespace LangtonsAnt.A307

open A219
open A234
open A243
open LangtonsAnt
open LangtonsAnt.A296

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### 1. The two forbidden local patterns (explicit) -/

/-- The `k = 2` forbidden pattern on four bits: both parity pairs split. -/
def a307_k2_matched (b0 b1 b2 b3 : Bool) : Bool :=
  decide (b0 ≠ b2 ∧ b1 ≠ b3)

/-- The `k = 4` forbidden pattern on eight bits: each parity half has exactly
two black cells. -/
def a307_k4_matched (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  decide (A219.cnt [b0, b2, b4, b6] = 2 ∧ A219.cnt [b1, b3, b5, b7] = 2)

/-- The width-2 matched-prefix predicate read from the first four bits of a list. -/
def a307_match2List (l : List Bool) : Bool :=
  match l.take 4 with
  | b0 :: b1 :: b2 :: b3 :: _ => a307_k2_matched b0 b1 b2 b3
  | _ => false

/-- The width-4 matched-prefix predicate read from the first eight bits of a list. -/
def a307_match4List (l : List Bool) : Bool :=
  match l.take 8 with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ => a307_k4_matched b0 b1 b2 b3 b4 b5 b6 b7
  | _ => false

/-- Width-2 matched-prefix predicate on a word. -/
def a307_match2 {L : Nat} (w : a296_Word L) : Bool := a307_match2List w.toList

/-- Width-4 matched-prefix predicate on a word. -/
def a307_match4 {L : Nat} (w : a296_Word L) : Bool := a307_match4List w.toList

/-- The two-pattern cut-free decision (no `k = 2` and no `k = 4` match). -/
def a307_cutFreeDec {L : Nat} (w : a296_Word L) : Bool :=
  !(a307_match2 w) && !(a307_match4 w)

/-- The cut-free decision for `n = 5` (reusing A296's `a296_cutFreeBelowDec`). -/
def a307_cutFree {L : Nat} (w : a296_Word L) : Bool := a296_cutFreeBelowDec 5 w

/-- Accept a bounded-prefix state: no `k = 2` match on the first four bits and
no `k = 4` match on the first eight bits. -/
def a307_acceptPrefix (p : List Bool) : Bool :=
  !(a307_match2List p) && !(a307_match4List p)

/-! ### 2. List / vector structural helpers -/

/-- A list of length at least 4 begins with four explicit elements. -/
theorem a307_exists_cons_four {l : List α} (h : 4 ≤ l.length) :
    ∃ a b c d rest, l = a :: b :: c :: d :: rest := by
  induction l with
  | nil => simp at h
  | cons a t =>
      cases t with
      | nil => simp at h
      | cons b t2 =>
          cases t2 with
          | nil => simp at h
          | cons c t3 =>
              cases t3 with
              | nil => simp at h
              | cons d rest => exact ⟨a, b, c, d, rest, rfl⟩

/-- A list of length at least 8 begins with eight explicit elements. -/
theorem a307_exists_cons_eight {l : List α} (h : 8 ≤ l.length) :
    ∃ a b c d e f g k rest, l = a :: b :: c :: d :: e :: f :: g :: k :: rest := by
  induction l with
  | nil => simp at h
  | cons a t =>
      cases t with
      | nil => simp at h
      | cons b t =>
          cases t with
          | nil => simp at h
          | cons c t =>
              cases t with
              | nil => simp at h
              | cons d t =>
                  cases t with
                  | nil => simp at h
                  | cons e t =>
                      cases t with
                      | nil => simp at h
                      | cons f t =>
                          cases t with
                          | nil => simp at h
                          | cons g t =>
                              cases t with
                              | nil => simp at h
                              | cons k rest => exact ⟨a, b, c, d, e, f, g, k, rest, rfl⟩

/-- `Vector.toList` has the vector's length. -/
theorem a307_toList_length {L : Nat} (w : a296_Word L) : w.toList.length = L := by
  unfold Vector.toList
  rw [Array.length_toList, Vector.size_toArray]

/-- The odd half of `a296_evOd l` has at most half the list's length. -/
theorem a307_evOd_od_length_le_half (l : List Bool) :
    (a296_evOd l).2.length ≤ l.length / 2 := by
  match l with
  | [] => simp [a296_evOd]
  | [a] => simp [a296_evOd]
  | a :: b :: rest =>
      simp only [a296_evOd, List.length_cons]
      have ih := a307_evOd_od_length_le_half rest
      omega

/-- The even half of `a296_evOd l` has at most half the list's length (rounded up). -/
theorem a307_evOd_ev_length_le_half (l : List Bool) :
    (a296_evOd l).1.length ≤ (l.length + 1) / 2 := by
  match l with
  | [] => simp [a296_evOd]
  | [a] => simp [a296_evOd]
  | a :: b :: rest =>
      simp only [a296_evOd, List.length_cons]
      have ih := a307_evOd_ev_length_le_half rest
      omega

/-- `a296_evOd` on an 8-element prefix is the four even/odd bits interleaved. -/
theorem a307_evOd_cons_eight (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (rest : List Bool) :
    a296_evOd (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
    (b0 :: b2 :: b4 :: b6 :: (a296_evOd rest).1, b1 :: b3 :: b5 :: b7 :: (a296_evOd rest).2) := by
  simp [a296_evOd]

/-- Two bits have exactly one black cell iff the two bits differ. -/
theorem a307_cnt_pair_eq_one {a b : Bool} :
    A219.cnt [a, b] = 1 ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- `decide` respects `↔` (a small congruence lemma, no `Classical.choice`). -/
theorem a307_decide_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  cases hp : decide p <;> cases hq : decide q
  · rfl
  · have hq' : q := of_decide_eq_true hq
    have hp' : p := h.mpr hq'
    have : decide p = true := decide_eq_true_iff.mpr hp'
    rw [hp] at this
    contradiction
  · have hp' : p := of_decide_eq_true hp
    have hq' : q := h.mp hp'
    have : decide q = true := decide_eq_true_iff.mpr hq'
    rw [hq] at this
    contradiction
  · rfl

/-! ### 3. Uniform transport and the match criterion -/

/-- The interleaved row of a word (`ev` = even-index bits, `od` = odd-index bits). -/
def a307_row {L : Nat} (w : a296_Word L) : Row :=
  ⟨(a296_evOd w.toList).1, (a296_evOd w.toList).2⟩

/-- Uniform match: all four rows equal the same row `p`. -/
def a307_MatchAtUniform (k : Nat) (p : Row) : Prop :=
  A219.MatchAt (k : Int) p p p p

/-- Decidability of the uniform match. -/
instance a307_instDecidableMatchAtUniform (k : Nat) (p : Row) :
    Decidable (a307_MatchAtUniform k p) := by
  unfold a307_MatchAtUniform
  infer_instance

/-- `a296_toBlock w` is the uniform block `(r, r, r, r)`. -/
theorem a307_toBlock_eq {L : Nat} (w : a296_Word L) :
    a296_toBlock w = (a307_row w, a307_row w, a307_row w, a307_row w) := by
  rfl

/-- The half-width-`k` prefix of the transported block is the uniform block of
the prefix row `(ev[:k], od[:k])`. -/
theorem a307_prefBlock_uniform {L : Nat} (w : a296_Word L) (k : Nat) :
    A243.prefBlock (a296_toBlock w) k =
      (A234.pref (a307_row w) k, A234.pref (a307_row w) k,
       A234.pref (a307_row w) k, A234.pref (a307_row w) k) := by
  simp [A243.prefBlock, a307_toBlock_eq]

/-- `a296_prefixMatchedDec k w` is the uniform-match decision on the prefix row. -/
theorem a307_prefixMatchedDec_iff_uniform {L : Nat} (w : a296_Word L) (k : Nat) :
    a296_prefixMatchedDec k w = decide (a307_MatchAtUniform k (A234.pref (a307_row w) k)) := by
  unfold a296_prefixMatchedDec a307_MatchAtUniform
  rw [a307_prefBlock_uniform]

/-- **The uniform match criterion.**  `MatchAt k (p,p,p,p)` holds exactly when
`p` has half-width `k` and its two halves carry the same number of black cells
that together total `k`. -/
theorem a307_matchAt_uniform_iff (p : Row) (k : Nat) :
    A219.MatchAt (k : Int) p p p p ↔
      p.ev.length = k ∧ p.od.length = k ∧ A219.cnt p.ev = A219.cnt p.od ∧
      A219.cnt p.ev + A219.cnt p.od = k := by
  constructor
  · intro h
    unfold A219.MatchAt at h
    rcases h with ⟨w0, _w1, _w2, _w3, e0, _e1, e2, _e3⟩
    unfold A219.Width at w0
    rcases w0 with ⟨hevI, hodI⟩
    have hev : p.ev.length = k := by omega
    have hod : p.od.length = k := by omega
    unfold A219.Row.ones A219.Row.sgn at e0 e2
    have hce : A219.cnt p.ev = A219.cnt p.od := by omega
    have hsum : A219.cnt p.ev + A219.cnt p.od = k := by omega
    exact ⟨hev, hod, hce, hsum⟩
  · intro h
    rcases h with ⟨hev, hod, hce, hsum⟩
    unfold A219.MatchAt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold A219.Width; constructor <;> omega
    · unfold A219.Width; constructor <;> omega
    · unfold A219.Width; constructor <;> omega
    · unfold A219.Width; constructor <;> omega
    · unfold A219.Row.ones A219.Row.sgn; omega
    · unfold A219.Row.ones A219.Row.sgn; omega
    · unfold A219.Row.ones A219.Row.sgn; omega
    · unfold A219.Row.ones A219.Row.sgn; omega

/-- For odd `k = 2*m+1` a uniform match is impossible. -/
theorem a307_matchAt_uniform_odd_impossible {m : Nat} (p : Row) (k : Nat)
    (hk : k = 2 * m + 1) :
    ¬ A219.MatchAt (k : Int) p p p p := by
  intro h
  have hc := (a307_matchAt_uniform_iff p k).mp h
  have h2 : 2 * A219.cnt p.ev = k := by omega
  rw [hk] at h2
  omega

/-- The width-2 prefix row for four bits: `ev = [b0, b2]`, `od = [b1, b3]`. -/
def a307_row2 (b0 b1 b2 b3 : Bool) : Row := ⟨[b0, b2], [b1, b3]⟩

/-- The width-4 prefix row for eight bits. -/
def a307_row4 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Row :=
  ⟨[b0, b2, b4, b6], [b1, b3, b5, b7]⟩

/-- The uniform width-2 match on `⟨[b0,b2],[b1,b3]⟩` is exactly the two-xor
pattern `b0 ≠ b2 ∧ b1 ≠ b3`. -/
theorem a307_matchAt_uniform_two_iff (b0 b1 b2 b3 : Bool) :
    a307_MatchAtUniform 2 (a307_row2 b0 b1 b2 b3) ↔ (b0 ≠ b2) ∧ (b1 ≠ b3) := by
  unfold a307_MatchAtUniform
  rw [a307_matchAt_uniform_iff]
  simp only [a307_row2]
  constructor
  · intro h
    rcases h with ⟨_, _, hce, hsum⟩
    have hsum2 : A219.cnt [b0, b2] + A219.cnt [b0, b2] = 2 := by
      rw [← hce] at hsum
      exact hsum
    have htwo : 2 * A219.cnt [b0, b2] = 2 := by
      rw [Nat.two_mul]
      exact hsum2
    have hc0 : A219.cnt [b0, b2] = 1 := Nat.mul_left_cancel (by decide : 0 < 2) htwo
    have hc1 : A219.cnt [b1, b3] = 1 := hce ▸ hc0
    exact ⟨(a307_cnt_pair_eq_one).mp hc0, (a307_cnt_pair_eq_one).mp hc1⟩
  · intro h
    rcases h with ⟨h0, h1⟩
    have hc0 : A219.cnt [b0, b2] = 1 := (a307_cnt_pair_eq_one).mpr h0
    have hc1 : A219.cnt [b1, b3] = 1 := (a307_cnt_pair_eq_one).mpr h1
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> omega

/-- The uniform width-4 match on the eight-bit row is exactly "each parity half
carries two black cells". -/
theorem a307_matchAt_uniform_four_iff (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    a307_MatchAtUniform 4 (a307_row4 b0 b1 b2 b3 b4 b5 b6 b7) ↔
      (A219.cnt [b0, b2, b4, b6] = 2) ∧ (A219.cnt [b1, b3, b5, b7] = 2) := by
  unfold a307_MatchAtUniform
  rw [a307_matchAt_uniform_iff]
  simp only [a307_row4]
  constructor
  · intro h
    rcases h with ⟨_, _, hce, hsum⟩
    have hsum2 : A219.cnt [b0, b2, b4, b6] + A219.cnt [b0, b2, b4, b6] = 4 := by
      rw [← hce] at hsum
      exact hsum
    have htwo : 2 * A219.cnt [b0, b2, b4, b6] = 4 := by
      rw [Nat.two_mul]
      exact hsum2
    have hc0 : A219.cnt [b0, b2, b4, b6] = 2 := by
      apply Nat.mul_left_cancel (n := 2) (m := A219.cnt [b0, b2, b4, b6]) (k := 2)
      · decide
      · simpa using htwo
    have hc1 : A219.cnt [b1, b3, b5, b7] = 2 := hce ▸ hc0
    exact ⟨hc0, hc1⟩
  · intro h
    rcases h with ⟨h0, h1⟩
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> omega

/-- The width-2 prefix row of a word is the `⟨[b0,b2],[b1,b3]⟩` row, once the
first four bits are known. -/
theorem a307_pref_row_eq_row2 {L : Nat} (w : a296_Word L) (b0 b1 b2 b3 : Bool)
    (hshape : w.toList = b0 :: b1 :: b2 :: b3 :: rest) :
    A234.pref (a307_row w) 2 = a307_row2 b0 b1 b2 b3 := by
  unfold a307_row A234.pref a307_row2
  rw [hshape]
  simp [a296_evOd]

/-- The width-4 prefix row of a word is the eight-bit row, once the first eight
bits are known. -/
theorem a307_pref_row_eq_row4 {L : Nat} (w : a296_Word L)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
    (hshape : w.toList = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) :
    A234.pref (a307_row w) 4 = a307_row4 b0 b1 b2 b3 b4 b5 b6 b7 := by
  unfold a307_row A234.pref a307_row4
  rw [hshape]
  have h := a307_evOd_cons_eight b0 b1 b2 b3 b4 b5 b6 b7 rest
  rw [h]
  simp

/-! ### 4. The bit-level bridge to the decision -/

/-- The width-2 matched-prefix predicate is false on lists shorter than 4. -/
theorem a307_match2List_eq_false_of_lt4 {l : List Bool} (h : l.length < 4) :
    a307_match2List l = false := by
  unfold a307_match2List
  have htake : l.take 4 = l := List.take_of_length_le (by omega)
  rw [htake]
  induction l with
  | nil => rfl
  | cons a t =>
      cases t with
      | nil => rfl
      | cons b t2 =>
          cases t2 with
          | nil => rfl
          | cons c t3 =>
              cases t3 with
              | nil => rfl
              | cons d rest =>
                  simp only [List.length_cons, List.length_nil] at h
                  omega

/-- The width-4 matched-prefix predicate is false on lists shorter than 8. -/
theorem a307_match4List_eq_false_of_lt8 {l : List Bool} (h : l.length < 8) :
    a307_match4List l = false := by
  unfold a307_match4List
  have htake : l.take 8 = l := List.take_of_length_le (by omega)
  rw [htake]
  induction l with
  | nil => rfl
  | cons a t =>
      cases t with
      | nil => rfl
      | cons b t =>
          cases t with
          | nil => rfl
          | cons c t =>
              cases t with
              | nil => rfl
              | cons d t =>
                  cases t with
                  | nil => rfl
                  | cons e t =>
                      cases t with
                      | nil => rfl
                      | cons f t =>
                          cases t with
                          | nil => rfl
                          | cons g t =>
                              cases t with
                              | nil => rfl
                              | cons h t =>
                                  simp only [List.length_cons, List.length_nil] at h
                                  omega

/-- For words of length `< 4` the width-2 prefix is never matched. -/
theorem a307_not_matchAt_uniform_two_of_lt4 {L : Nat} (w : a296_Word L) (hL : L < 4) :
    ¬ a307_MatchAtUniform 2 (A234.pref (a307_row w) 2) := by
  intro hm
  have hc := (a307_matchAt_uniform_iff (A234.pref (a307_row w) 2) 2).mp hm
  rcases hc with ⟨_, hod, _, _⟩
  unfold A234.pref a307_row at hod
  rw [List.length_take] at hod
  have hlen : w.toList.length = L := a307_toList_length w
  have hb := a307_evOd_od_length_le_half (w.toList)
  rw [hlen] at hb
  have hdiv : L / 2 < 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)
  have hmin : min 2 ((a296_evOd (w.toList)).2.length) = (a296_evOd (w.toList)).2.length := by
    apply Nat.min_eq_right
    omega
  rw [hmin] at hod
  omega

/-- For words of length `< 8` the width-4 prefix is never matched. -/
theorem a307_not_matchAt_uniform_four_of_lt8 {L : Nat} (w : a296_Word L) (hL : L < 8) :
    ¬ a307_MatchAtUniform 4 (A234.pref (a307_row w) 4) := by
  intro hm
  have hc := (a307_matchAt_uniform_iff (A234.pref (a307_row w) 4) 4).mp hm
  rcases hc with ⟨_, hod, _, _⟩
  unfold A234.pref a307_row at hod
  rw [List.length_take] at hod
  have hlen : w.toList.length = L := a307_toList_length w
  have hb := a307_evOd_od_length_le_half (w.toList)
  rw [hlen] at hb
  have hdiv : L / 2 < 4 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)
  have hmin : min 4 ((a296_evOd (w.toList)).2.length) = (a296_evOd (w.toList)).2.length := by
    apply Nat.min_eq_right
    omega
  rw [hmin] at hod
  omega

/-- **The width-2 bit pattern is exactly `a296_prefixMatchedDec 2`.** -/
theorem a307_match2_eq_prefixMatched {L : Nat} (w : a296_Word L) :
    a307_match2 w = a296_prefixMatchedDec 2 w := by
  by_cases hL : 4 ≤ L
  · have hlen : w.toList.length = L := a307_toList_length w
    rcases a307_exists_cons_four (l := w.toList) (by omega) with ⟨b0, b1, b2, b3, rest, hshape⟩
    unfold a307_match2 a307_match2List
    rw [hshape]
    rw [show (b0 :: b1 :: b2 :: b3 :: rest).take 4 = [b0, b1, b2, b3] by rfl]
    rw [a307_prefixMatchedDec_iff_uniform w 2]
    rw [a307_pref_row_eq_row2 w b0 b1 b2 b3 hshape]
    unfold a307_k2_matched
    rw [show decide (a307_MatchAtUniform 2 (a307_row2 b0 b1 b2 b3)) = decide (b0 ≠ b2 ∧ b1 ≠ b3) by
          exact a307_decide_congr (a307_matchAt_uniform_two_iff b0 b1 b2 b3)]
  · have hlt : L < 4 := by omega
    have hm : a307_match2 w = false := by
      unfold a307_match2
      exact a307_match2List_eq_false_of_lt4 (by
        have hlen : w.toList.length = L := a307_toList_length w
        omega)
    rw [hm]
    rw [a307_prefixMatchedDec_iff_uniform w 2]
    symm
    rw [decide_eq_false_iff_not]
    exact a307_not_matchAt_uniform_two_of_lt4 w hlt

/-- **The width-4 bit pattern is exactly `a296_prefixMatchedDec 4`.** -/
theorem a307_match4_eq_prefixMatched {L : Nat} (w : a296_Word L) :
    a307_match4 w = a296_prefixMatchedDec 4 w := by
  by_cases hL : 8 ≤ L
  · have hlen : w.toList.length = L := a307_toList_length w
    rcases a307_exists_cons_eight (l := w.toList) (by omega) with ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hshape⟩
    unfold a307_match4 a307_match4List
    rw [hshape]
    rw [show (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).take 8 = [b0, b1, b2, b3, b4, b5, b6, b7] by rfl]
    rw [a307_prefixMatchedDec_iff_uniform w 4]
    rw [a307_pref_row_eq_row4 w b0 b1 b2 b3 b4 b5 b6 b7 hshape]
    unfold a307_k4_matched
    rw [show decide (a307_MatchAtUniform 4 (a307_row4 b0 b1 b2 b3 b4 b5 b6 b7)) =
        decide (A219.cnt [b0, b2, b4, b6] = 2 ∧ A219.cnt [b1, b3, b5, b7] = 2) by
          exact a307_decide_congr (a307_matchAt_uniform_four_iff b0 b1 b2 b3 b4 b5 b6 b7)]
  · have hlt : L < 8 := by omega
    have hm : a307_match4 w = false := by
      unfold a307_match4
      exact a307_match4List_eq_false_of_lt8 (by
        have hlen : w.toList.length = L := a307_toList_length w
        omega)
    rw [hm]
    rw [a307_prefixMatchedDec_iff_uniform w 4]
    symm
    rw [decide_eq_false_iff_not]
    exact a307_not_matchAt_uniform_four_of_lt8 w hlt

/-- The width-1 prefix is never matched (odd width). -/
theorem a307_prefixMatchedDec_one_false {L : Nat} (w : a296_Word L) :
    a296_prefixMatchedDec 1 w = false := by
  rw [a307_prefixMatchedDec_iff_uniform w 1]
  rw [decide_eq_false_iff_not]
  simpa [a307_MatchAtUniform] using
    a307_matchAt_uniform_odd_impossible (m := 0) (A234.pref (a307_row w) 1) 1 (by decide)

/-- The width-3 prefix is never matched (odd width). -/
theorem a307_prefixMatchedDec_three_false {L : Nat} (w : a296_Word L) :
    a296_prefixMatchedDec 3 w = false := by
  rw [a307_prefixMatchedDec_iff_uniform w 3]
  rw [decide_eq_false_iff_not]
  simpa [a307_MatchAtUniform] using
    a307_matchAt_uniform_odd_impossible (m := 1) (A234.pref (a307_row w) 3) 3 (by decide)

/-- **`CutFreeBelow 5` collapses to "no width-2 and no width-4 match"** (Bool equality). -/
theorem a307_cutFreeBelowDec_five_eq {L : Nat} (w : a296_Word L) :
    a296_cutFreeBelowDec 5 w = (!(a296_prefixMatchedDec 2 w) && !(a296_prefixMatchedDec 4 w)) := by
  unfold a296_cutFreeBelowDec
  rw [show List.range 5 = [0, 1, 2, 3, 4] by rfl]
  have h1 : a296_prefixMatchedDec 1 w = false := a307_prefixMatchedDec_one_false w
  have h3 : a296_prefixMatchedDec 3 w = false := a307_prefixMatchedDec_three_false w
  simp [h1, h3]

/-- **The two-pattern decision is exactly `a296_cutFreeBelowDec 5`.** -/
theorem a307_cutFreeDec_eq_cutFreeBelowDec {L : Nat} (w : a296_Word L) :
    a307_cutFreeDec w = a296_cutFreeBelowDec 5 w := by
  unfold a307_cutFreeDec
  rw [a307_match2_eq_prefixMatched w, a307_match4_eq_prefixMatched w]
  rw [a307_cutFreeBelowDec_five_eq w]

/-! ### 5. The window-8 upper bound (8 bits determine the decision) -/

/-- Reading the width-2 predicate off `take 8` equals reading it off the word. -/
theorem a307_match2List_take8_eq {L : Nat} (w : a296_Word L) :
    a307_match2List (w.toList.take 8) = a307_match2List w.toList := by
  unfold a307_match2List
  rw [List.take_take]
  rfl

/-- Reading the width-4 predicate off `take 8` equals reading it off the word. -/
theorem a307_match4List_take8_eq {L : Nat} (w : a296_Word L) :
    a307_match4List (w.toList.take 8) = a307_match4List w.toList := by
  unfold a307_match4List
  rw [List.take_take]
  rfl

/-- **The window-8 upper bound.**  For EVERY `L`, the cut-free decision is a
function of the first 8 bits only:
`a307_cutFree w = a307_acceptPrefix (w.toList.take 8)`. -/
theorem a307_cutFree_eq_prefix8 {L : Nat} (w : a296_Word L) :
    a307_cutFree w = a307_acceptPrefix (w.toList.take 8) := by
  unfold a307_cutFree a307_acceptPrefix
  rw [a307_cutFreeBelowDec_five_eq w]
  have h2 : a307_match2List (w.toList.take 8) = a296_prefixMatchedDec 2 w := by
    rw [a307_match2List_take8_eq w]
    simpa [a307_match2] using a307_match2_eq_prefixMatched w
  have h4 : a307_match4List (w.toList.take 8) = a296_prefixMatchedDec 4 w := by
    rw [a307_match4List_take8_eq w]
    simpa [a307_match4] using a307_match4_eq_prefixMatched w
  rw [← h2, ← h4]

/-- **Agreement on the first 8 bits forces agreement of the decision.** -/
theorem a307_cutFree_eq_of_prefix8_eq {L1 L2 : Nat} (w1 : a296_Word L1) (w2 : a296_Word L2)
    (h : w1.toList.take 8 = w2.toList.take 8) :
    a307_cutFree w1 = a307_cutFree w2 := by
  rw [a307_cutFree_eq_prefix8 w1, a307_cutFree_eq_prefix8 w2]
  unfold a307_acceptPrefix
  rw [h]

/-! ### 6. The window-7 lower bound (explicit witnesses) -/

/-- Witness 1 (`11110000`): bits 0..6 agree with witness 2, bit 7 = 0. -/
def a307_w1 : a296_Word 8 :=
  #v[true, true, true, true, false, false, false, false]

/-- Witness 2 (`11110001`): bits 0..6 agree with witness 1, bit 7 = 1. -/
def a307_w2 : a296_Word 8 :=
  #v[true, true, true, true, false, false, false, true]

/-- Witness 1 at length 10 (tail `00`). -/
def a307_w1_10 : a296_Word 10 :=
  #v[true, true, true, true, false, false, false, false, false, false]

/-- Witness 2 at length 10 (tail `00`). -/
def a307_w2_10 : a296_Word 10 :=
  #v[true, true, true, true, false, false, false, true, false, false]

/-- `a307_w1` and `a307_w2` agree on their first 7 bits. -/
theorem a307_w1_agree_seven : a307_w1.toList.take 7 = a307_w2.toList.take 7 := by
  decide

/-- `a307_w1 = 11110000` is NOT cut-free (its width-4 pattern matches). -/
theorem a307_w1_not_cutFree : a307_cutFree a307_w1 = false := by
  decide

/-- `a307_w2 = 11110001` IS cut-free. -/
theorem a307_w2_cutFree : a307_cutFree a307_w2 = true := by
  decide

/-- The two words differ in cut-freeness. -/
theorem a307_w1_w2_diff : a307_cutFree a307_w1 ≠ a307_cutFree a307_w2 := by
  rw [a307_w1_not_cutFree, a307_w2_cutFree]
  decide

/-- **Width 7 is not enough (L = 8).**  Two length-8 words agree on their first
7 bits but differ in cut-freeness. -/
theorem a307_width_seven_not_enough_L8 :
    ∃ w1 w2 : a296_Word 8, w1.toList.take 7 = w2.toList.take 7 ∧ a307_cutFree w1 ≠ a307_cutFree w2 := by
  refine ⟨a307_w1, a307_w2, ?_, ?_⟩
  · exact a307_w1_agree_seven
  · exact a307_w1_w2_diff

/-- `a307_w1_10` and `a307_w2_10` agree on their first 7 bits. -/
theorem a307_w1_10_agree_seven : a307_w1_10.toList.take 7 = a307_w2_10.toList.take 7 := by
  decide

/-- `a307_w1_10` is NOT cut-free. -/
theorem a307_w1_10_not_cutFree : a307_cutFree a307_w1_10 = false := by
  decide

/-- `a307_w2_10` IS cut-free. -/
theorem a307_w2_10_cutFree : a307_cutFree a307_w2_10 = true := by
  decide

/-- The two length-10 words differ in cut-freeness. -/
theorem a307_w1_10_w2_10_diff : a307_cutFree a307_w1_10 ≠ a307_cutFree a307_w2_10 := by
  rw [a307_w1_10_not_cutFree, a307_w2_10_cutFree]
  decide

/-- **Width 7 is not enough (L = 10).**  Two length-10 words agree on their
first 7 bits but differ in cut-freeness. -/
theorem a307_width_seven_not_enough_L10 :
    ∃ w1 w2 : a296_Word 10, w1.toList.take 7 = w2.toList.take 7 ∧ a307_cutFree w1 ≠ a307_cutFree w2 := by
  refine ⟨a307_w1_10, a307_w2_10, ?_, ?_⟩
  · exact a307_w1_10_agree_seven
  · exact a307_w1_10_w2_10_diff

/-! ### 7. Explicit positive witness (non-vacuity) -/

/-- An explicit cut-free word of length 8 (`11110001`). -/
theorem a307_cutFree_witness_positive :
    ∃ w : a296_Word 8, a307_cutFree w = true := by
  exact ⟨a307_w2, a307_w2_cutFree⟩

/-! ### 8. The headline: window 8 is the minimal (sharp) width -/

/-- **Window 8 is sharp for `n = 5`.**  Width 7 is INSUFFICIENT (explicit
witnesses at `L = 8`) AND width 8 is SUFFICIENT (for all words of any length).
The conjunction is the complete locality statement: the minimal window length
is exactly 8. -/
theorem a307_window_eight_sharp :
    (∃ w1 w2 : a296_Word 8, w1.toList.take 7 = w2.toList.take 7 ∧ a307_cutFree w1 ≠ a307_cutFree w2) ∧
    (∀ {L1 L2 : Nat} (w1 : a296_Word L1) (w2 : a296_Word L2),
      w1.toList.take 8 = w2.toList.take 8 → a307_cutFree w1 = a307_cutFree w2) := by
  constructor
  · exact a307_width_seven_not_enough_L8
  · intro L1 L2 w1 w2 h
    exact a307_cutFree_eq_of_prefix8_eq w1 w2 h

/-! ### 9. What this does NOT license

  * NO claim for `n ≠ 5`.  The two forbidden patterns (width-2 and width-4)
    and the window-8 sharpness are proved ONLY for the `n = 5` decision
    `a296_cutFreeBelowDec 5`.  Nothing here says width 8 is sharp (or even a
    valid window) for any other `n`.
  * NO two-sided subshift / SFT claim.  The forbidden patterns are anchored at
    the START of the word (bits 0..3 and 0..7); `take 8` is a PREFIX window of
    a finite word.  No statement about a bi-infinite sequence or a subshift of
    finite type is asserted.
  * NO ant-trajectory or density-of-states conclusion.  All statements are
    closed-block combinatorics over the uniform transport `a296_toBlock`; the
    ant's trajectory is untouched.
  These disclaimers are recorded (NOT asserted) as `def : Prop` below.
-/

/-- **DISCLAIMED / NOT ASSERTED** `def : Prop`: the claim that width 8 is sharp
for EVERY `n` (only `n = 5` is proved).  Never asserted. -/
def a307_window_eight_sharp_all_n_not_licensed : Prop :=
  ∀ n : Nat,
    (∃ w1 w2 : a296_Word 8, w1.toList.take 7 = w2.toList.take 7 ∧
      a296_cutFreeBelowDec n w1 ≠ a296_cutFreeBelowDec n w2) ∧
    (∀ {L1 L2 : Nat} (w1 : a296_Word L1) (w2 : a296_Word L2),
      w1.toList.take 8 = w2.toList.take 8 → a296_cutFreeBelowDec n w1 = a296_cutFreeBelowDec n w2)

/-! ### 10. Axiom audit (one line per theorem above) -/

set_option format.width 200

#print axioms LangtonsAnt.A307.a307_exists_cons_four
#print axioms LangtonsAnt.A307.a307_exists_cons_eight
#print axioms LangtonsAnt.A307.a307_toList_length
#print axioms LangtonsAnt.A307.a307_evOd_od_length_le_half
#print axioms LangtonsAnt.A307.a307_evOd_ev_length_le_half
#print axioms LangtonsAnt.A307.a307_evOd_cons_eight
#print axioms LangtonsAnt.A307.a307_cnt_pair_eq_one
#print axioms LangtonsAnt.A307.a307_decide_congr
#print axioms LangtonsAnt.A307.a307_toBlock_eq
#print axioms LangtonsAnt.A307.a307_prefBlock_uniform
#print axioms LangtonsAnt.A307.a307_prefixMatchedDec_iff_uniform
#print axioms LangtonsAnt.A307.a307_matchAt_uniform_iff
#print axioms LangtonsAnt.A307.a307_matchAt_uniform_odd_impossible
#print axioms LangtonsAnt.A307.a307_matchAt_uniform_two_iff
#print axioms LangtonsAnt.A307.a307_matchAt_uniform_four_iff
#print axioms LangtonsAnt.A307.a307_pref_row_eq_row2
#print axioms LangtonsAnt.A307.a307_pref_row_eq_row4
#print axioms LangtonsAnt.A307.a307_match2List_eq_false_of_lt4
#print axioms LangtonsAnt.A307.a307_match4List_eq_false_of_lt8
#print axioms LangtonsAnt.A307.a307_not_matchAt_uniform_two_of_lt4
#print axioms LangtonsAnt.A307.a307_not_matchAt_uniform_four_of_lt8
#print axioms LangtonsAnt.A307.a307_match2_eq_prefixMatched
#print axioms LangtonsAnt.A307.a307_match4_eq_prefixMatched
#print axioms LangtonsAnt.A307.a307_prefixMatchedDec_one_false
#print axioms LangtonsAnt.A307.a307_prefixMatchedDec_three_false
#print axioms LangtonsAnt.A307.a307_cutFreeBelowDec_five_eq
#print axioms LangtonsAnt.A307.a307_cutFreeDec_eq_cutFreeBelowDec
#print axioms LangtonsAnt.A307.a307_match2List_take8_eq
#print axioms LangtonsAnt.A307.a307_match4List_take8_eq
#print axioms LangtonsAnt.A307.a307_cutFree_eq_prefix8
#print axioms LangtonsAnt.A307.a307_cutFree_eq_of_prefix8_eq
#print axioms LangtonsAnt.A307.a307_w1_agree_seven
#print axioms LangtonsAnt.A307.a307_w1_not_cutFree
#print axioms LangtonsAnt.A307.a307_w2_cutFree
#print axioms LangtonsAnt.A307.a307_w1_w2_diff
#print axioms LangtonsAnt.A307.a307_width_seven_not_enough_L8
#print axioms LangtonsAnt.A307.a307_w1_10_agree_seven
#print axioms LangtonsAnt.A307.a307_w1_10_not_cutFree
#print axioms LangtonsAnt.A307.a307_w2_10_cutFree
#print axioms LangtonsAnt.A307.a307_w1_10_w2_10_diff
#print axioms LangtonsAnt.A307.a307_width_seven_not_enough_L10
#print axioms LangtonsAnt.A307.a307_cutFree_witness_positive
#print axioms LangtonsAnt.A307.a307_window_eight_sharp

-- `def : Prop` (NOT a theorem, never asserted): `a307_window_eight_sharp_all_n_not_licensed`.

end LangtonsAnt.A307
