import A297CutFreeDensityThreePoints

/-!
  A305CutFreeEqualityRegion — Front A, round 34, lane P3 (single owned file).

  THE EXACT EQUALITY REGION of the `n = 5` cut-free census under the uniform
  transport `a296_toBlock` (interleave even/odd columns into one row, replicate
  the row four times):

      4 ≤ L ≤ 7  ⟹  4 · |cutFreeList 5 L| = 3 · 2^L,

  and the sharp converse

      8 ≤ L      ⟹  4 · |cutFreeList 5 L| < 3 · 2^L  (hence ≠).

  WHY.  `a296_cutFreeBelowDec 5` checks half-width `k ∈ {1,2,3,4}`.  For the
  uniform transport a width-`k` prefix is matched only when BOTH parity halves
  have at least `k` bits (the `Width k` clause of `MatchAt`), and for odd `k`
  the equal-count + total-`k` equations are unsatisfiable.  Hence:

    * `k ∈ {1,3}` never matches (odd width, `2·cnt = k` impossible);
    * `k = 4` is not yet active when `⌊L/2⌋ < 4`, i.e. when `L ≤ 7`
      (the odd half has only `L/2 ≤ 3` bits, so `Width 4` fails);
    * so for `4 ≤ L ≤ 7` the whole decision reduces to the `k = 2` clause.

  The width-2 clause is exactly the "two-xor" predicate `b0 ≠ b2 ∧ b1 ≠ b3`,
  whose words form precisely one quarter of all words (`2^(L-2)` of `2^L`).
  Therefore `|cutFreeList 5 L| = 2^L - 2^(L-2) = 3·2^(L-2)`, i.e. the 3/4
  ceiling is attained at every `4 ≤ L ≤ 7`.  At `L = 8` the `k = 4` clause
  becomes active and the census drops to `172 < 192`, and the doubling lemma
  (`|cutFree (L+1)| = 2·|cutFree L|` for `L ≥ 8`) propagates that strict gap
  to every `L ≥ 8`.

  COMPONENTS REQUIRED BY THE BRIEF:
    (a) `L ≤ 7 → ⌊L/2⌋ < 4`  —  `a305_evOd_lengths` + `a305_row_od_length`
        (the odd half has length exactly `L/2`), giving the width/length
        arithmetic;
    (b) the `k = 4` branch is the constant-true clause on `L ≤ 7`
        (`a305_prefixMatchedDec_four_false_of_le_seven`, used in
        `a305_cutFreeBelow_five_eq_not_k2`), so only the `k = 2` exclusion
        remains;
    (c) the `k = 2` exclusion removes exactly `2^(L-2)` words
        (`a305_k2_fraction`), a general exact counting lemma proved by base
        `L = 4` (`decide` over 16 words) + doubling induction — NOT a
        128-word `decide` for `L = 7`.
  The boundary is sharp: `a305_not_equality_from_eight` proves the strict
  inequality (hence `≠`) for every `L ≥ 8` via `|cutFree L| = 172·2^(L-8)`.

  TRUST BOUNDARY.  Everything is closed-block combinatorics over the uniform
  transport; no trajectory assertion about the ant, no `C < 2` counting law,
  and no claim about any richer word→block map is made.

  TIER: KERNEL.  Every `theorem` below is printed; `#print axioms` reports at
  most `[propext, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`, no
  `Classical.choice`, no `Lean.trustCompiler`, no custom axiom).
-/

namespace LangtonsAnt.A305

open A219
open A223
open A234
open A243
open LangtonsAnt
open LangtonsAnt.A295
open LangtonsAnt.A296

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### 1. The width/length arithmetic: `⌊L/2⌋` is the odd-half length -/

/-- Two bits have exactly one `true` iff they differ. -/
theorem a305_cnt_pair_eq_one {a b : Bool} :
    cnt [a, b] = 1 ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- `a296_evOd` splits an even-length list into two equal halves. -/
theorem a305_evOd_even_len {n : Nat} (l : List Bool) (h : l.length = 2 * n) :
    (a296_evOd l).1.length = n ∧ (a296_evOd l).2.length = n := by
  induction n generalizing l with
  | zero =>
      cases l with
      | nil => constructor <;> rfl
      | cons b t => simp only [List.length_cons, List.length_nil] at h; omega
  | succ n ih =>
      cases l with
      | nil => simp only [List.length_nil] at h; omega
      | cons b t =>
          cases t with
          | nil => simp only [List.length_cons, List.length_nil] at h; omega
          | cons b' rest =>
              have hrest : rest.length = 2 * n := by
                have : (b :: b' :: rest).length = 2 * (n + 1) := h
                simp only [List.length_cons] at this
                omega
              have ih' := ih rest hrest
              have hstep : a296_evOd (b :: b' :: rest) = (b :: (a296_evOd rest).1, b' :: (a296_evOd rest).2) := rfl
              rw [hstep]
              rcases ih' with ⟨he, ho⟩
              simp [List.length_cons, he, ho]

/-- `a296_evOd` splits an odd-length list into halves `n+1` (even) and `n` (odd). -/
theorem a305_evOd_odd_len {n : Nat} (l : List Bool) (h : l.length = 2 * n + 1) :
    (a296_evOd l).1.length = n + 1 ∧ (a296_evOd l).2.length = n := by
  induction n generalizing l with
  | zero =>
      cases l with
      | nil => simp only [List.length_nil] at h; omega
      | cons b t =>
          cases t with
          | nil => constructor <;> rfl
          | cons b' rest => simp only [List.length_cons, List.length_nil] at h; omega
  | succ n ih =>
      cases l with
      | nil => simp only [List.length_nil] at h; omega
      | cons b t =>
          cases t with
          | nil => simp only [List.length_cons, List.length_nil] at h; omega
          | cons b' rest =>
              have hrest : rest.length = 2 * n + 1 := by
                have : (b :: b' :: rest).length = 2 * (n + 1) + 1 := h
                simp only [List.length_cons] at this
                omega
              have ih' := ih rest hrest
              have hstep : a296_evOd (b :: b' :: rest) = (b :: (a296_evOd rest).1, b' :: (a296_evOd rest).2) := rfl
              rw [hstep]
              rcases ih' with ⟨he, ho⟩
              simp [List.length_cons, he, ho]

/-- **The exact parity-half lengths.**  `a296_evOd l` has even half of length
`⌈|l|/2⌉ = (|l|+1)/2` and odd half of length `⌊|l|/2⌋ = |l|/2`. -/
theorem a305_evOd_lengths (l : List Bool) :
    (a296_evOd l).1.length = (l.length + 1) / 2 ∧
    (a296_evOd l).2.length = l.length / 2 := by
  let n := l.length / 2
  by_cases hpar : l.length % 2 = 0
  · have hlen : l.length = 2 * n := by omega
    rcases a305_evOd_even_len l hlen with ⟨he, ho⟩
    constructor
    · rw [he]
      change n = (l.length + 1) / 2
      omega
    · rw [ho]
  · have hodd : l.length % 2 = 1 := by omega
    have hlen : l.length = 2 * n + 1 := by omega
    rcases a305_evOd_odd_len l hlen with ⟨he, ho⟩
    constructor
    · rw [he]
      change n + 1 = (l.length + 1) / 2
      omega
    · rw [ho]

/-- The interleaved row of a word (`ev` = even-index bits, `od` = odd-index bits). -/
def a305_row {L : Nat} (w : a296_Word L) : Row :=
  ⟨(a296_evOd w.toList).1, (a296_evOd w.toList).2⟩

/-- `a296_toBlock w` is the uniform block `(r, r, r, r)`. -/
theorem a305_toBlock_eq {L : Nat} (w : a296_Word L) :
    a296_toBlock w = (a305_row w, a305_row w, a305_row w, a305_row w) := by
  rfl

/-- `Vector.toList` has the vector's length. -/
theorem a305_toList_length {L : Nat} (w : a296_Word L) : w.toList.length = L := by
  unfold Vector.toList
  rw [Array.length_toList, Vector.size_toArray]

/-- The odd half of the interleaved row has length exactly `⌊L/2⌋`. -/
theorem a305_row_od_length {L : Nat} (w : a296_Word L) : (a305_row w).od.length = L / 2 := by
  unfold a305_row
  have hlen : w.toList.length = L := a305_toList_length w
  have hl := a305_evOd_lengths w.toList
  rw [hlen] at hl
  exact hl.2

/-! ### 2. The two-xor predicate and its exact quarter count -/

/-- The two-xor word predicate as a decidable `Bool`: `b0 ≠ b2 ∧ b1 ≠ b3`,
read from the first four bits of `w`.  For words of length `< 4` it is `false`. -/
def a305_two_xor_dec (w : a296_Word L) : Bool :=
  match w.toList with
  | b0 :: b1 :: b2 :: b3 :: _ => (b0 != b2) && (b1 != b3)
  | _ => false

/-- The width-2 prefix row for four bits: `ev = [b0, b2]`, `od = [b1, b3]`. -/
def a305_row2 (b0 b1 b2 b3 : Bool) : Row := ⟨[b0, b2], [b1, b3]⟩

/-- A list of length at least 4 begins with four explicit elements. -/
theorem a305_exists_cons_four {l : List α} (h : 4 ≤ l.length) :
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
              | cons d rest =>
                  exact ⟨a, b, c, d, rest, rfl⟩

/-- Pushing a bit appends it to the list. -/
theorem a305_toList_push {L : Nat} (w : a296_Word L) (b : Bool) :
    (w.push b).toList = w.toList ++ [b] := by
  unfold Vector.toList Vector.push
  rw [Array.toList_push]

/-- Appending a bit does not change the first four bits (for `L ≥ 4`), hence
does not change the two-xor predicate. -/
theorem a305_two_xor_dec_push {L : Nat} (w : a296_Word L) (b : Bool) (hL : 4 ≤ L) :
    a305_two_xor_dec (w.push b) = a305_two_xor_dec w := by
  have hlen : w.toList.length = L := a305_toList_length w
  unfold a305_two_xor_dec
  rw [a305_toList_push]
  rcases a305_exists_cons_four (l := w.toList) (by omega) with ⟨b0, b1, b2, b3, rest, hshape⟩
  rw [hshape]
  simp

/-- Doubling lemma: for `L ≥ 4`, the number of two-xor words of length `L+1`
is twice the number of length `L`, because the last bit is irrelevant to the
first four bits. -/
theorem a305_countP_double {L : Nat} (hL : 4 ≤ L) :
    (a296_allWords (L + 1)).countP a305_two_xor_dec = 2 * (a296_allWords L).countP a305_two_xor_dec := by
  rw [show a296_allWords (L + 1) =
      (a296_allWords L).map (fun t => t.push false) ++ (a296_allWords L).map (fun t => t.push true) by rfl]
  rw [List.countP_append, List.countP_map, List.countP_map]
  have hf : (a296_allWords L).countP (a305_two_xor_dec ∘ fun t => t.push false) =
      (a296_allWords L).countP a305_two_xor_dec := by
    apply List.countP_congr
    intro w hw
    constructor <;> intro h
    · simpa [a305_two_xor_dec_push w false hL] using h
    · simpa [a305_two_xor_dec_push w false hL] using h
  have ht : (a296_allWords L).countP (a305_two_xor_dec ∘ fun t => t.push true) =
      (a296_allWords L).countP a305_two_xor_dec := by
    apply List.countP_congr
    intro w hw
    constructor <;> intro h
    · simpa [a305_two_xor_dec_push w true hL] using h
    · simpa [a305_two_xor_dec_push w true hL] using h
  rw [hf, ht]
  omega

/-- **The two-xor quarter.**  For every length `L ≥ 4`, exactly `2^(L-2)`
words (one quarter of `2^L`) satisfy `b0 ≠ b2 ∧ b1 ≠ b3`.  Base `L = 4` is a
`decide` over 16 words; the step doubles by `a305_countP_double`. -/
theorem a305_k2_fraction (L : Nat) (hL : 4 ≤ L) :
    (a296_allWords L).countP a305_two_xor_dec = 2 ^ (L - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction m with
  | zero => decide
  | succ m ih =>
      have hge : 4 ≤ 4 + m := by omega
      rw [show 4 + (m + 1) = (4 + m) + 1 by omega]
      rw [a305_countP_double hge]
      rw [ih hge]
      rw [show 4 + m + 1 - 2 = (4 + m - 2) + 1 by omega]
      rw [Nat.pow_succ]
      rw [Nat.mul_comm]

/-! ### 3. The uniform match criterion and the prefix-matched bridge -/

/-- Uniform match: all four rows equal the same row `p`. -/
def a305_MatchAtUniform (k : Nat) (p : Row) : Prop :=
  A219.MatchAt (k : Int) p p p p

/-- Decidability of the uniform match, inherited from `A219.MatchAt`. -/
instance a305_instDecidableMatchAtUniform (k : Nat) (p : Row) :
    Decidable (a305_MatchAtUniform k p) := by
  unfold a305_MatchAtUniform
  infer_instance

/-- A row of width 2 with exactly one `true` in each parity class matches
itself at half-width 2. -/
theorem a305_matchAt_two_self (r : Row) (hev : r.ev.length = 2) (hod : r.od.length = 2)
    (cev : cnt r.ev = 1) (cod : cnt r.od = 1) :
    MatchAt 2 r r r r := by
  unfold MatchAt
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?e0, ?e1, ?e2, ?e3⟩
  · exact (by omega : (r.ev.length : Int) = 2)
  · exact (by omega : (r.od.length : Int) = 2)
  · exact (by omega : (r.ev.length : Int) = 2)
  · exact (by omega : (r.od.length : Int) = 2)
  · exact (by omega : (r.ev.length : Int) = 2)
  · exact (by omega : (r.od.length : Int) = 2)
  · exact (by omega : (r.ev.length : Int) = 2)
  · exact (by omega : (r.od.length : Int) = 2)
  · unfold Row.ones Row.sgn
    have hevI : (cnt r.ev : Int) = 1 := by omega
    have hodI : (cnt r.od : Int) = 1 := by omega
    omega
  · unfold Row.ones Row.sgn
    have hevI : (cnt r.ev : Int) = 1 := by omega
    have hodI : (cnt r.od : Int) = 1 := by omega
    omega
  · unfold Row.ones Row.sgn
    have hevI : (cnt r.ev : Int) = 1 := by omega
    have hodI : (cnt r.od : Int) = 1 := by omega
    omega
  · unfold Row.ones Row.sgn
    have hevI : (cnt r.ev : Int) = 1 := by omega
    have hodI : (cnt r.od : Int) = 1 := by omega
    omega

/-- The width-2 row `⟨[b0,b2],[b1,b3]⟩` matches itself when `b0 ≠ b2` and
`b1 ≠ b3`. -/
theorem a305_matchAt_two_of_xor {b0 b1 b2 b3 : Bool} (h0 : b0 ≠ b2) (h1 : b1 ≠ b3) :
    MatchAt 2 (a305_row2 b0 b1 b2 b3) (a305_row2 b0 b1 b2 b3)
      (a305_row2 b0 b1 b2 b3) (a305_row2 b0 b1 b2 b3) := by
  apply a305_matchAt_two_self
  · rfl
  · rfl
  · exact (a305_cnt_pair_eq_one).mpr h0
  · exact (a305_cnt_pair_eq_one).mpr h1

/-- `a305_two_xor_dec w = true` forces the width-2 prefix of the transported
block to be matched: the prefix row is exactly `⟨[b0,b2],[b1,b3]⟩`. -/
theorem a305_matchAt_two_of_two_xor_dec {L : Nat} (w : a296_Word L) (hL : 4 ≤ L)
    (hx : a305_two_xor_dec w = true) :
    MatchAt 2 (prefBlock (a296_toBlock w) 2).1 (prefBlock (a296_toBlock w) 2).2.1
      (prefBlock (a296_toBlock w) 2).2.2.1 (prefBlock (a296_toBlock w) 2).2.2.2 := by
  have hlen : w.toList.length = L := a305_toList_length w
  rcases a305_exists_cons_four (l := w.toList) (by omega) with ⟨b0, b1, b2, b3, rest, hshape⟩
  unfold a305_two_xor_dec at hx
  rw [hshape] at hx
  simp at hx
  obtain ⟨h0, h1⟩ := hx
  have h02 : b0 ≠ b2 := by
    intro hh; subst hh; simp at h0
  have h13 : b1 ≠ b3 := by
    intro hh; subst hh; simp at h1
  have hpre : prefBlock (a296_toBlock w) 2 =
      (a305_row2 b0 b1 b2 b3, a305_row2 b0 b1 b2 b3, a305_row2 b0 b1 b2 b3, a305_row2 b0 b1 b2 b3) := by
    unfold a296_toBlock prefBlock
    rw [hshape]
    simp [a296_evOd, A234.pref, a305_row2]
  rw [hpre]
  exact a305_matchAt_two_of_xor h02 h13

/-- `CutFreeBelow 5` of the transported block forbids the two-xor predicate:
if `b0 ≠ b2 ∧ b1 ≠ b3` then the width-2 prefix is matched, contradicting
cut-freeness at `k = 2`. -/
theorem a305_cutFreeBelow_not_two_xor_dec {L : Nat} (w : a296_Word L) (hL : 4 ≤ L)
    (hcf : CutFreeBelow 5 (a296_toBlock w)) :
    a305_two_xor_dec w = false := by
  by_cases hx : a305_two_xor_dec w = true
  · have hm := a305_matchAt_two_of_two_xor_dec w hL hx
    have hnot := hcf 2 (by decide) (by decide)
    exact False.elim (hnot hm)
  · cases hd : a305_two_xor_dec w with
    | false => rfl
    | true => exact False.elim (hx hd)

/-- The half-width-`k` prefix of the transported block is the uniform block of the
prefix row `(ev[:k], od[:k])`. -/
theorem a305_prefBlock_uniform {L : Nat} (w : a296_Word L) (k : Nat) :
    prefBlock (a296_toBlock w) k =
      (A234.pref (a305_row w) k, A234.pref (a305_row w) k,
       A234.pref (a305_row w) k, A234.pref (a305_row w) k) := by
  simp [prefBlock, a305_toBlock_eq]

/-- `a296_prefixMatchedDec k w` is the uniform-match decision on the prefix row. -/
theorem a305_prefixMatchedDec_iff_uniform {L : Nat} (w : a296_Word L) (k : Nat) :
    a296_prefixMatchedDec k w = decide (a305_MatchAtUniform k (A234.pref (a305_row w) k)) := by
  unfold a296_prefixMatchedDec a305_MatchAtUniform
  rw [a305_prefBlock_uniform]

/-- **The uniform match criterion.**  `MatchAt k (p,p,p,p)` holds exactly when
`p` has half-width `k` and its two halves carry the same number of black cells
that together total `k`. -/
theorem a305_matchAt_uniform_iff (p : Row) (k : Nat) :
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

/-! ### 4. Odd widths never match, and `k = 4` is inactive for `L ≤ 7` -/

/-- For odd `k = 2*m+1` a uniform match is impossible: the criterion forces
`2 * cnt ev = k`. -/
theorem a305_prefixMatchedDec_odd_false {L : Nat} {k m : Nat} (w : a296_Word L)
    (hk : k = 2 * m + 1) :
    a296_prefixMatchedDec k w = false := by
  rw [a305_prefixMatchedDec_iff_uniform w k]
  rw [decide_eq_false_iff_not]
  intro hm
  have hc := (a305_matchAt_uniform_iff (A234.pref (a305_row w) k) k).mp hm
  have h2 : 2 * cnt (A234.pref (a305_row w) k).ev = k := by omega
  rw [hk] at h2
  omega

/-- **`k = 4` is not yet active at `L ≤ 7`.**  For every word of length `L ≤ 7`
the odd half has only `L/2 ≤ 3` bits, so `Width 4` fails and the half-width-4
prefix is never matched (`a296_prefixMatchedDec 4 w = false` for all `w`). -/
theorem a305_prefixMatchedDec_four_false_of_le_seven {L : Nat} (w : a296_Word L)
    (hL : L ≤ 7) :
    a296_prefixMatchedDec 4 w = false := by
  rw [a305_prefixMatchedDec_iff_uniform w 4]
  rw [decide_eq_false_iff_not]
  intro hm
  have hc := (a305_matchAt_uniform_iff (A234.pref (a305_row w) 4) 4).mp hm
  rcases hc with ⟨_hev, hod, _hce, _hsum⟩
  have hod_le : (a305_row w).od.length ≤ 3 := by
    rw [a305_row_od_length w]
    omega
  have hle : (a305_row w).od.length ≤ 4 := by omega
  change ((a305_row w).od.take 4).length = 4 at hod
  rw [List.take_of_length_le hle] at hod
  omega

/-! ### 5. For `L ≤ 7` the whole decision reduces to the `k = 2` clause -/

/-- **The reduction.**  For `L ≤ 7`, `a296_cutFreeBelowDec 5 w` is exactly the
negation of the width-2 match: the odd widths `k = 1, 3` never match and the
`k = 4` clause is the constant `true`. -/
theorem a305_cutFreeBelow_five_eq_not_k2 {L : Nat} (w : a296_Word L) (hL : L ≤ 7) :
    a296_cutFreeBelowDec 5 w = !(a296_prefixMatchedDec 2 w) := by
  unfold a296_cutFreeBelowDec
  rw [show List.range 5 = [0, 1, 2, 3, 4] by rfl]
  have h1 : a296_prefixMatchedDec 1 w = false := a305_prefixMatchedDec_odd_false w (by decide : 1 = 2 * 0 + 1)
  have h3 : a296_prefixMatchedDec 3 w = false := a305_prefixMatchedDec_odd_false w (by decide : 3 = 2 * 1 + 1)
  have h4 : a296_prefixMatchedDec 4 w = false := a305_prefixMatchedDec_four_false_of_le_seven w hL
  simp [h1, h3, h4]

/-- Converse of the width-2 bridge: a matched width-2 prefix forces the
two-xor predicate (`b0 ≠ b2 ∧ b1 ≠ b3`). -/
theorem a305_two_xor_of_prefixMatched_two {L : Nat} (w : a296_Word L) (hL : 4 ≤ L)
    (h : a296_prefixMatchedDec 2 w = true) :
    a305_two_xor_dec w = true := by
  have hlen : w.toList.length = L := a305_toList_length w
  rcases a305_exists_cons_four (l := w.toList) (by omega) with ⟨b0, b1, b2, b3, rest, hshape⟩
  have hm : a305_MatchAtUniform 2 (A234.pref (a305_row w) 2) := by
    rw [a305_prefixMatchedDec_iff_uniform w 2] at h
    exact of_decide_eq_true h
  have hc := (a305_matchAt_uniform_iff (A234.pref (a305_row w) 2) 2).mp hm
  rcases hc with ⟨_hev2, _hod2, hce, hsum⟩
  change cnt ((a305_row w).ev.take 2) = cnt ((a305_row w).od.take 2) at hce
  change cnt ((a305_row w).ev.take 2) + cnt ((a305_row w).od.take 2) = 2 at hsum
  have hce1 : cnt ((a305_row w).ev.take 2) = 1 := by omega
  have hshape_row : (a305_row w).ev = b0 :: b2 :: (a296_evOd rest).1 ∧
                     (a305_row w).od = b1 :: b3 :: (a296_evOd rest).2 := by
    unfold a305_row
    rw [hshape]
    simp [a296_evOd]
  have hev2 : (a305_row w).ev.take 2 = [b0, b2] := by
    rw [hshape_row.1]
    rfl
  rw [hev2] at hce1
  have h02 : b0 ≠ b2 := (a305_cnt_pair_eq_one).mp hce1
  have hce2 : cnt ((a305_row w).od.take 2) = 1 := by omega
  have hod2 : (a305_row w).od.take 2 = [b1, b3] := by
    rw [hshape_row.2]
    rfl
  rw [hod2] at hce2
  have h13 : b1 ≠ b3 := (a305_cnt_pair_eq_one).mp hce2
  unfold a305_two_xor_dec
  rw [hshape]
  simp [h02, h13]

/-- Forward direction of the width-2 bridge: the two-xor predicate forces a
matched width-2 prefix. -/
theorem a305_prefixMatched_two_of_two_xor {L : Nat} (w : a296_Word L) (hL : 4 ≤ L)
    (hx : a305_two_xor_dec w = true) :
    a296_prefixMatchedDec 2 w = true := by
  unfold a296_prefixMatchedDec
  exact decide_eq_true (a305_matchAt_two_of_two_xor_dec w hL hx)

/-- **The width-2 bridge.**  `a296_prefixMatchedDec 2 w` equals the two-xor
predicate `a305_two_xor_dec w` (for `L ≥ 4`). -/
theorem a305_prefixMatched_two_eq_two_xor {L : Nat} (w : a296_Word L) (hL : 4 ≤ L) :
    a296_prefixMatchedDec 2 w = a305_two_xor_dec w := by
  cases h : a296_prefixMatchedDec 2 w <;> cases hx : a305_two_xor_dec w
  · rfl
  · have hp := a305_prefixMatched_two_of_two_xor w hL (by simp [hx])
    rw [hp] at h
    cases h
  · have hx' := a305_two_xor_of_prefixMatched_two w hL (by simp [h])
    rw [hx'] at hx
    cases hx
  · rfl

/-- **The cut-free decision is the complement of two-xor, for `4 ≤ L ≤ 7`.** -/
theorem a305_cutFreeBelow_five_iff_not_two_xor {L : Nat} (w : a296_Word L)
    (hL4 : 4 ≤ L) (hL7 : L ≤ 7) :
    a296_cutFreeBelowDec 5 w = true ↔ a305_two_xor_dec w = false := by
  constructor
  · intro h
    have hcf : CutFreeBelow 5 (a296_toBlock w) := (a296_cutFreeBelowDec_iff 5 w).mp h
    exact a305_cutFreeBelow_not_two_xor_dec w hL4 hcf
  · intro htx
    have hred : a296_cutFreeBelowDec 5 w = !(a296_prefixMatchedDec 2 w) := a305_cutFreeBelow_five_eq_not_k2 w hL7
    have hk2 : a296_prefixMatchedDec 2 w = a305_two_xor_dec w := a305_prefixMatched_two_eq_two_xor w hL4
    simp [hred, hk2, htx]

/-! ### 6. The main theorem: the 3/4 equality region `4 ≤ L ≤ 7` -/

/-- The complement filter count: `|filter (¬p) l| = |l| - countP p l`. -/
theorem a305_filter_not_length {l : List α} (p : α → Bool) :
    (l.filter (fun a => !p a)).length = l.length - l.countP p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hle : xs.countP p ≤ xs.length := List.countP_le_length
      simp only [List.filter_cons, List.countP_cons]
      by_cases hp : p x = true
      · simp [hp, ih]
      · simp [hp, ih]
        omega

/-- `countP (¬p) l = |l| - countP p l`. -/
theorem a305_countP_not {l : List α} (p : α → Bool) :
    l.countP (fun a => !p a) = l.length - l.countP p := by
  rw [List.countP_eq_length_filter, a305_filter_not_length]

/-- `2^L = 4 · 2^(L-2)` for `L ≥ 4`. -/
theorem a305_pow_eq_four_mul_pow_sub_two {L : Nat} (hL : 4 ≤ L) :
    2 ^ L = 4 * 2 ^ (L - 2) := by
  have h : L = (L - 2) + 2 := by omega
  have hp : 2 ^ L = 2 ^ ((L - 2) + 2) := congrArg (fun n => 2 ^ n) h
  rw [hp, Nat.pow_add]
  have h2 : 2 ^ 2 = 4 := by decide
  rw [h2, Nat.mul_comm]

/-- The cut-free census below 5 equals the complement of the two-xor quarter,
for `4 ≤ L ≤ 7`. -/
theorem a305_countP_cutFree_eq_not_two_xor {L : Nat} (hL4 : 4 ≤ L) (hL7 : L ≤ 7) :
    (a296_allWords L).countP (a296_cutFreeBelowDec 5) =
    (a296_allWords L).countP (fun w => !a305_two_xor_dec w) := by
  apply List.countP_congr
  intro w hw
  rw [a305_cutFreeBelow_five_iff_not_two_xor w hL4 hL7]
  cases h : a305_two_xor_dec w <;> simp [h]

/-- **The exact census for `4 ≤ L ≤ 7`:** `|cutFreeList 5 L| = 2^L - 2^(L-2)`. -/
theorem a305_cutFree_length_L_le7 {L : Nat} (hL4 : 4 ≤ L) (hL7 : L ≤ 7) :
    (a296_cutFreeList 5 L).length = 2 ^ L - 2 ^ (L - 2) := by
  rw [a296_cutFreeList_length_eq_countP]
  rw [a305_countP_cutFree_eq_not_two_xor hL4 hL7]
  rw [a305_countP_not]
  rw [a296_card_words, a305_k2_fraction L hL4]

/-- **MAIN THEOREM.**  `4 ≤ L → L ≤ 7 → 4 · |cutFreeList 5 L| = 3 · 2^L`. -/
theorem a305_equality_region (L : Nat) (hL4 : 4 ≤ L) (hL7 : L ≤ 7) :
    (a296_cutFreeList 5 L).length * 4 = 3 * 2 ^ L := by
  have h := a305_cutFree_length_L_le7 hL4 hL7
  rw [h]
  have hp : 2 ^ L = 4 * 2 ^ (L - 2) := a305_pow_eq_four_mul_pow_sub_two hL4
  rw [hp]
  omega

/-! ### 7. The sharp boundary: `L ≥ 8` is strictly below 3/4 -/

/-- A list of length at least 8 begins with eight explicit elements. -/
theorem a305_exists_cons_eight {l : List α} (h : 8 ≤ l.length) :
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
                              | cons k rest =>
                                  exact ⟨a, b, c, d, e, f, g, k, rest, rfl⟩

/-- `a296_evOd` on an 8-element prefix is the four even/odd bits interleaved. -/
theorem a305_evOd_cons_eight (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (rest : List Bool) :
    a296_evOd (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
    (b0 :: b2 :: b4 :: b6 :: (a296_evOd rest).1, b1 :: b3 :: b5 :: b7 :: (a296_evOd rest).2) := by
  simp [a296_evOd]

/-- Appending a bit leaves the first 4 even-index and first 4 odd-index bits
unchanged when the list has length at least 8. -/
theorem a305_evOd_push_take4 {l : List Bool} (b : Bool) (h : 8 ≤ l.length) :
    ((a296_evOd (l ++ [b])).1).take 4 = ((a296_evOd l).1).take 4 ∧
    ((a296_evOd (l ++ [b])).2).take 4 = ((a296_evOd l).2).take 4 := by
  rcases a305_exists_cons_eight (l := l) h with ⟨b0,b1,b2,b3,b4,b5,b6,b7,rest,hshape⟩
  rw [hshape]
  simp only [List.cons_append]
  have h1 := a305_evOd_cons_eight b0 b1 b2 b3 b4 b5 b6 b7 rest
  have h2 := a305_evOd_cons_eight b0 b1 b2 b3 b4 b5 b6 b7 (rest ++ [b])
  rw [h1, h2]
  constructor <;> rfl

/-- If two lists agree on their first 4 entries, they agree on their first `k`
entries for every `k ≤ 4`. -/
theorem a305_take_eq_of_take4 {l l' : List Bool} (h : l.take 4 = l'.take 4) (k : Nat) (hk : k ≤ 4) :
    l.take k = l'.take k := by
  have hm : min k 4 = k := Nat.min_eq_left hk
  calc
    l.take k = (l.take 4).take k := by rw [List.take_take, hm]
    _ = (l'.take 4).take k := by rw [h]
    _ = l'.take k := by rw [List.take_take, hm]

/-- The half-width-`k` prefix of the transported block is unchanged by appending
a bit, for `L ≥ 8` and `k ≤ 4`. -/
theorem a305_prefBlock_push {L : Nat} (w : a296_Word L) (b : Bool) (hL : 8 ≤ L) (k : Nat) (hk : k ≤ 4) :
    prefBlock (a296_toBlock (w.push b)) k = prefBlock (a296_toBlock w) k := by
  rw [a305_toBlock_eq (w.push b), a305_toBlock_eq w]
  unfold prefBlock a305_row A234.pref
  rw [a305_toList_push]
  have hlen : w.toList.length = L := a305_toList_length w
  have h4 := a305_evOd_push_take4 (l := w.toList) b (by omega)
  have hev := a305_take_eq_of_take4 h4.1 k hk
  have hod := a305_take_eq_of_take4 h4.2 k hk
  simp [hev, hod]

/-- `a296_prefixMatchedDec k` is unchanged by appending a bit, for `L ≥ 8`, `k ≤ 4`. -/
theorem a305_prefixMatchedDec_push {L : Nat} (w : a296_Word L) (b : Bool) (hL : 8 ≤ L) (k : Nat) (hk : k ≤ 4) :
    a296_prefixMatchedDec k (w.push b) = a296_prefixMatchedDec k w := by
  unfold a296_prefixMatchedDec
  rw [a305_prefBlock_push w b hL k hk]

/-- `a296_cutFreeBelowDec 5` is unchanged by appending a bit, for `L ≥ 8`. -/
theorem a305_cutFreeBelowDec_push {L : Nat} (w : a296_Word L) (b : Bool) (hL : 8 ≤ L) :
    a296_cutFreeBelowDec 5 (w.push b) = a296_cutFreeBelowDec 5 w := by
  unfold a296_cutFreeBelowDec
  rw [show List.range 5 = [0,1,2,3,4] by rfl]
  have h1 := a305_prefixMatchedDec_push w b hL 1 (by decide)
  have h2 := a305_prefixMatchedDec_push w b hL 2 (by decide)
  have h3 := a305_prefixMatchedDec_push w b hL 3 (by decide)
  have h4 := a305_prefixMatchedDec_push w b hL 4 (by decide)
  simp [h1, h2, h3, h4]

/-- Doubling lemma for the cut-free census below 5, valid for `L ≥ 8`. -/
theorem a305_countP_double_cutFree {L : Nat} (hL : 8 ≤ L) :
    (a296_allWords (L + 1)).countP (a296_cutFreeBelowDec 5) = 2 * (a296_allWords L).countP (a296_cutFreeBelowDec 5) := by
  rw [show a296_allWords (L + 1) =
      (a296_allWords L).map (fun t => t.push false) ++ (a296_allWords L).map (fun t => t.push true) by rfl]
  rw [List.countP_append, List.countP_map, List.countP_map]
  have hf : (a296_allWords L).countP (a296_cutFreeBelowDec 5 ∘ fun t => t.push false) =
      (a296_allWords L).countP (a296_cutFreeBelowDec 5) := by
    apply List.countP_congr
    intro w hw
    constructor <;> intro h
    · simpa [a305_cutFreeBelowDec_push w false hL] using h
    · simpa [a305_cutFreeBelowDec_push w false hL] using h
  have ht : (a296_allWords L).countP (a296_cutFreeBelowDec 5 ∘ fun t => t.push true) =
      (a296_allWords L).countP (a296_cutFreeBelowDec 5) := by
    apply List.countP_congr
    intro w hw
    constructor <;> intro h
    · simpa [a305_cutFreeBelowDec_push w true hL] using h
    · simpa [a305_cutFreeBelowDec_push w true hL] using h
  rw [hf, ht]
  omega

/-- The cut-free census doubles under a bit-append, for `L ≥ 8`. -/
theorem a305_cutFreeList_length_double {L : Nat} (hL : 8 ≤ L) :
    (a296_cutFreeList 5 (L + 1)).length = 2 * (a296_cutFreeList 5 L).length := by
  rw [a296_cutFreeList_length_eq_countP, a296_cutFreeList_length_eq_countP]
  exact a305_countP_double_cutFree hL

/-- **The `43/64` plateau from `L ≥ 8`:** `|cutFreeList 5 L| = 172 · 2^(L-8)`. -/
theorem a305_cutFree_count_from_eight (L : Nat) (hL : 8 ≤ L) :
    (a296_cutFreeList 5 L).length = 172 * 2 ^ (L - 8) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction m with
  | zero => simp [A297.a297_cutFree_count_L8]
  | succ m ih =>
      have hge : 8 ≤ 8 + m := by omega
      rw [show 8 + (m + 1) = (8 + m) + 1 by omega]
      rw [a305_cutFreeList_length_double hge]
      rw [ih hge]
      rw [show 8 + m + 1 - 8 = (8 + m - 8) + 1 by omega]
      rw [Nat.pow_succ]
      ac_rfl

/-- `256 · 2^(L-8) = 2^L` for `L ≥ 8`. -/
theorem a305_pow_sub_eight {L : Nat} (hL : 8 ≤ L) : 256 * 2 ^ (L - 8) = 2 ^ L := by
  have h28 : 2 ^ 8 = 256 := by decide
  have h' : 2 ^ L = 2 ^ ((L - 8) + 8) := congrArg (fun n => 2 ^ n) (by omega : L = (L - 8) + 8)
  have hsplit : 2 ^ L = 2 ^ (L - 8) * 2 ^ 8 := by
    rw [h', Nat.pow_add]
  rw [← h28, hsplit, Nat.mul_comm]

/-- **Strictly below 3/4 for `L ≥ 8`:** `4 · |cutFreeList 5 L| < 3 · 2^L`
(`688 · 2^(L-8) < 768 · 2^(L-8)`). -/
theorem a305_three_quarters_strict_from_eight (L : Nat) (hL : 8 ≤ L) :
    (a296_cutFreeList 5 L).length * 4 < 3 * 2 ^ L := by
  rw [a305_cutFree_count_from_eight L hL]
  have hpow := a305_pow_sub_eight hL
  have hxpos : 0 < 2 ^ (L - 8) := Nat.pow_pos (by decide : 0 < 2)
  calc
    172 * 2 ^ (L - 8) * 4 = 172 * 4 * 2 ^ (L - 8) := by ac_rfl
    _ = 688 * 2 ^ (L - 8) := by omega
    _ < 768 * 2 ^ (L - 8) := by omega
    _ = 3 * 256 * 2 ^ (L - 8) := by omega
    _ = 3 * (256 * 2 ^ (L - 8)) := by ac_rfl
    _ = 3 * 2 ^ L := by rw [hpow]

/-- **The sharp boundary.**  For `L ≥ 8` the equality `4 · |cutFreeList 5 L| =
3 · 2^L` FAILS (in fact the census is strictly below the 3/4 ceiling). -/
theorem a305_not_equality_from_eight (L : Nat) (hL : 8 ≤ L) :
    ¬ ((a296_cutFreeList 5 L).length * 4 = 3 * 2 ^ L) := by
  intro h
  have hlt := a305_three_quarters_strict_from_eight L hL
  rw [h] at hlt
  exact (Nat.lt_irrefl _) hlt

/-! ### 8. Explicit inhabited witnesses (zero-axiom inhabiting lemmas) -/

/-- `L = 7`: the all-`false` word is cut-free. -/
theorem a305_cutFree_witness_L7 :
    ∃ w : a296_Word 7, w ∈ a296_cutFreeList 5 7 := by
  refine ⟨#v[false, false, false, false, false, false, false], ?_⟩
  rw [a296_mem_cutFreeList]
  exact (a296_cutFreeBelowDec_iff 5 (#v[false, false, false, false, false, false, false])).mp (by decide)

/-- `L = 7`: `1100000` has a matched width-2 prefix, so it is not cut-free. -/
theorem a305_nonCutFree_witness_L7 :
    ∃ w : a296_Word 7, w ∉ a296_cutFreeList 5 7 := by
  refine ⟨#v[true, true, false, false, false, false, false], ?_⟩
  rw [a296_mem_cutFreeList]
  intro h
  have hd : a296_cutFreeBelowDec 5 (#v[true, true, false, false, false, false, false]) = true :=
    (a296_cutFreeBelowDec_iff 5 (#v[true, true, false, false, false, false, false])).mpr h
  have hf : a296_cutFreeBelowDec 5 (#v[true, true, false, false, false, false, false]) = false := by decide
  rw [hf] at hd
  contradiction

/-! ### 9. What this does NOT license

  * No `C < 2` counting law is claimed.  The uniform transport has exact
    growth rate 2 from `L ≥ 8` (`|cutFree L| = 172·2^(L-8)`), so any
    `C < 2` law would need a richer word→block map, which is untouched.
  * No trajectory or density-of-states conclusion about the ant is made.
  * The equality `4·|cutFree L| = 3·2^L` is proved only for `4 ≤ L ≤ 7`;
    for `L ≥ 8` it is strictly below the 3/4 ceiling.  No `∀ even L` law is
    claimed.
  * The `43/64` plateau (`L ≥ 8`) is a uniform-transport statement only.
  These disclaimers are recorded (NOT asserted) as `def : Prop` below.
-/

/-- **DISCLAIMED / NOT ASSERTED** `def : Prop`: the general `C < 2` counting
law this file does NOT license (and which, for the uniform transport, is
false).  Listed separately; never asserted. -/
def a305_C_lt_2_not_licensed : Prop :=
  ∃ (a b : Nat), b > 0 ∧ a < 2 * b ∧
    ∀ (n L : Nat), (a296_cutFreeList n L).length * b ^ L ≤ a ^ L

/-- **DISCLAIMED / NOT ASSERTED** `def : Prop`: the false claim that the 3/4
equality holds for every `L ≥ 4`.  The theorem proved here is exactly the
sharp region `4 ≤ L ≤ 7`; this `Prop` is never asserted. -/
def a305_all_L_equality_not_licensed : Prop :=
  ∀ L : Nat, 4 ≤ L → (a296_cutFreeList 5 L).length * 4 = 3 * 2 ^ L

/-! ### 10. Axiom audit (one line per theorem above) -/

#print axioms LangtonsAnt.A305.a305_cnt_pair_eq_one
#print axioms LangtonsAnt.A305.a305_evOd_even_len
#print axioms LangtonsAnt.A305.a305_evOd_odd_len
#print axioms LangtonsAnt.A305.a305_evOd_lengths
#print axioms LangtonsAnt.A305.a305_toBlock_eq
#print axioms LangtonsAnt.A305.a305_toList_length
#print axioms LangtonsAnt.A305.a305_row_od_length
#print axioms LangtonsAnt.A305.a305_exists_cons_four
#print axioms LangtonsAnt.A305.a305_toList_push
#print axioms LangtonsAnt.A305.a305_two_xor_dec_push
#print axioms LangtonsAnt.A305.a305_countP_double
#print axioms LangtonsAnt.A305.a305_k2_fraction
#print axioms LangtonsAnt.A305.a305_matchAt_two_self
#print axioms LangtonsAnt.A305.a305_matchAt_two_of_xor
#print axioms LangtonsAnt.A305.a305_matchAt_two_of_two_xor_dec
#print axioms LangtonsAnt.A305.a305_cutFreeBelow_not_two_xor_dec
#print axioms LangtonsAnt.A305.a305_prefBlock_uniform
#print axioms LangtonsAnt.A305.a305_prefixMatchedDec_iff_uniform
#print axioms LangtonsAnt.A305.a305_matchAt_uniform_iff
#print axioms LangtonsAnt.A305.a305_prefixMatchedDec_odd_false
#print axioms LangtonsAnt.A305.a305_prefixMatchedDec_four_false_of_le_seven
#print axioms LangtonsAnt.A305.a305_cutFreeBelow_five_eq_not_k2
#print axioms LangtonsAnt.A305.a305_two_xor_of_prefixMatched_two
#print axioms LangtonsAnt.A305.a305_prefixMatched_two_of_two_xor
#print axioms LangtonsAnt.A305.a305_prefixMatched_two_eq_two_xor
#print axioms LangtonsAnt.A305.a305_cutFreeBelow_five_iff_not_two_xor
#print axioms LangtonsAnt.A305.a305_filter_not_length
#print axioms LangtonsAnt.A305.a305_countP_not
#print axioms LangtonsAnt.A305.a305_pow_eq_four_mul_pow_sub_two
#print axioms LangtonsAnt.A305.a305_countP_cutFree_eq_not_two_xor
#print axioms LangtonsAnt.A305.a305_cutFree_length_L_le7
#print axioms LangtonsAnt.A305.a305_equality_region
#print axioms LangtonsAnt.A305.a305_exists_cons_eight
#print axioms LangtonsAnt.A305.a305_evOd_cons_eight
#print axioms LangtonsAnt.A305.a305_evOd_push_take4
#print axioms LangtonsAnt.A305.a305_take_eq_of_take4
#print axioms LangtonsAnt.A305.a305_prefBlock_push
#print axioms LangtonsAnt.A305.a305_prefixMatchedDec_push
#print axioms LangtonsAnt.A305.a305_cutFreeBelowDec_push
#print axioms LangtonsAnt.A305.a305_countP_double_cutFree
#print axioms LangtonsAnt.A305.a305_cutFreeList_length_double
#print axioms LangtonsAnt.A305.a305_cutFree_count_from_eight
#print axioms LangtonsAnt.A305.a305_pow_sub_eight
#print axioms LangtonsAnt.A305.a305_three_quarters_strict_from_eight
#print axioms LangtonsAnt.A305.a305_not_equality_from_eight
#print axioms LangtonsAnt.A305.a305_cutFree_witness_L7
#print axioms LangtonsAnt.A305.a305_nonCutFree_witness_L7

-- `def : Prop` (NOT theorems, never asserted): `a305_C_lt_2_not_licensed`,
-- `a305_all_L_equality_not_licensed`.

end LangtonsAnt.A305
