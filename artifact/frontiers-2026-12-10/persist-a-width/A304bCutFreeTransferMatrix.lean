import A296CutFreeSurvivorType

/-!
  A304bCutFreeTransferMatrix — Front A, round 34, lane P2 (transfer-matrix route).

  THE FINITE-STATE (TRANSFER-MATRIX) REPRESENTATION of the `n = 5` cut-free
  census under the uniform transport `a296_toBlock` (interleave even/odd columns
  into one row, replicate that row four times).

  WHAT IS PROVED (pure Lean 4 kernel; 0 `sorry`, 0 custom `axiom`,
  0 `native_decide`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`,
  0 `Classical.choice`):

  (1) THE TWO FORBIDDEN LOCAL PATTERNS, EXPLICIT.  Under the uniform transport
      `CutFreeBelow 5` is exactly "no uniform match at half-width `k = 2` and
      `k = 4`" (A298's criterion).  The `k = 2` forbidden pattern on the first
      four bits is `b0 ≠ b2 ∧ b1 ≠ b3`; the `k = 4` forbidden pattern on the
      first eight bits is `cnt [b0,b2,b4,b6] = 2 ∧ cnt [b1,b3,b5,b7] = 2`.
      These are defined as `a304b_k2_matched` / `a304b_k4_matched` and read off
      the word by the explicit `List.take`-based prefix predicates
      `a304b_match2List` / `a304b_match4List`.

  (2) A FINITE-DEPTH STATE CLASS AND ITS TRANSFER MATRIX.  The state is the
      bounded prefix (`List Bool` of length at most 8); the transition
      `a304b_step : List Bool → Bool → List Bool` appends a bit while the state
      has fewer than 8 bits and is then inert.  `a304b_run w` is the fold of
      `a304b_step` over `w`, and `a304b_run_eq_take8` proves the state is
      exactly `w.toList.take 8`.  `a304b_acceptPrefix` is the accept predicate,
      and `a304b_automaton_eq_cutFree` proves the automaton recognises exactly
      `a296_cutFreeBelowDec 5`:
          a304b_acceptPrefix (a304b_run w) = a296_cutFreeBelowDec 5 w.
      Hence the window length is the CONSTANT `w = 8` (it does not depend on
      `L`), and the cut-free language is a genuine finite-state language.

  (3) THE COLLAPSE RECURRENCE.  For `L ≥ 8` appending a bit leaves the first
      eight bits (and hence the whole cut-free decision) unchanged, so the
      census doubles:
          |cutFreeList 5 (L+1)| = 2 · |cutFreeList 5 L|   (L ≥ 8),
      proved kernel (append-invariance `a304b_cutFreeBelowDec_push`, NOT a
      long `decide`).  The only two transitions of the transfer matrix that
      prune are reading the 4th bit (`k = 2` becomes active) and the 8th bit
      (`k = 4` becomes active); both break points are recorded:
          |cutFree 4| = 12 < 16 = 2 · |cutFree 3|,
          |cutFree 8| = 172 < 192 = 2 · |cutFree 7|.
      From `L ≥ 8` onward the matrix is `2 × 2` on each of the 172 live
      8-prefix states, giving the exact plateau
          |cutFreeList 5 L| = 172 · 2^(L-8).

  (4) STATE/WINDOW NUMBERS.  Window length `w = 8`.  The reachable live
      prefixes of length `0..8` are counted `[1,2,4,8,12,24,48,96,172]`
      (total `367` live states); the length-8 layer has exactly `172` states.

  NOT CLAIMED.  See the "What this does NOT license" section at the end.
-/

namespace LangtonsAnt.A304b

open A219
open A234
open A243
open LangtonsAnt
open LangtonsAnt.A295
open LangtonsAnt.A296

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### 1. The two forbidden local patterns (explicit) -/

/-- The `k = 2` forbidden pattern on four bits: both parity pairs split. -/
def a304b_k2_matched (b0 b1 b2 b3 : Bool) : Bool :=
  decide (b0 ≠ b2 ∧ b1 ≠ b3)

/-- The `k = 4` forbidden pattern on eight bits: each parity half has exactly
two black cells. -/
def a304b_k4_matched (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  decide (A219.cnt [b0, b2, b4, b6] = 2 ∧ A219.cnt [b1, b3, b5, b7] = 2)

/-- The width-2 matched-prefix predicate read from the first four bits of a list. -/
def a304b_match2List (l : List Bool) : Bool :=
  match l.take 4 with
  | b0 :: b1 :: b2 :: b3 :: _ => a304b_k2_matched b0 b1 b2 b3
  | _ => false

/-- The width-4 matched-prefix predicate read from the first eight bits of a list. -/
def a304b_match4List (l : List Bool) : Bool :=
  match l.take 8 with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ => a304b_k4_matched b0 b1 b2 b3 b4 b5 b6 b7
  | _ => false

/-- Width-2 matched-prefix predicate on a word. -/
def a304b_match2 {L : Nat} (w : a296_Word L) : Bool := a304b_match2List w.toList

/-- Width-4 matched-prefix predicate on a word. -/
def a304b_match4 {L : Nat} (w : a296_Word L) : Bool := a304b_match4List w.toList

/-- The two-pattern cut-free decision (no `k = 2` and no `k = 4` match). -/
def a304b_cutFreeDec {L : Nat} (w : a296_Word L) : Bool :=
  !(a304b_match2 w) && !(a304b_match4 w)

/-! ### 2. The finite-depth state class (bounded prefix) -/

/-- Transition: append a bit while the bounded prefix has fewer than 8 bits. -/
def a304b_step (p : List Bool) (b : Bool) : List Bool :=
  if p.length < 8 then p ++ [b] else p

/-- The run of the automaton: fold `a304b_step` over the word bits. -/
def a304b_run {L : Nat} (w : a296_Word L) : List Bool :=
  (w.toList).foldl a304b_step []

/-- Accept a bounded-prefix state: no `k = 2` match on the first four bits and
no `k = 4` match on the first eight bits (both vacuously true when too short). -/
def a304b_acceptPrefix (p : List Bool) : Bool :=
  !(a304b_match2List p) && !(a304b_match4List p)

/-! ### 3. List / vector structural helpers -/

/-- A list of length at least 4 begins with four explicit elements. -/
theorem a304b_exists_cons_four {l : List α} (h : 4 ≤ l.length) :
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
theorem a304b_exists_cons_eight {l : List α} (h : 8 ≤ l.length) :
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
theorem a304b_toList_length {L : Nat} (w : a296_Word L) : w.toList.length = L := by
  unfold Vector.toList
  rw [Array.length_toList, Vector.size_toArray]

/-- Pushing a bit appends it to the list. -/
theorem a304b_toList_push {L : Nat} (w : a296_Word L) (b : Bool) :
    (w.push b).toList = w.toList ++ [b] := by
  unfold Vector.toList Vector.push
  rw [Array.toList_push]

/-- The odd half of `a296_evOd l` has at most half the list's length. -/
theorem a304b_evOd_od_length_le_half (l : List Bool) :
    (a296_evOd l).2.length ≤ l.length / 2 := by
  match l with
  | [] => simp [a296_evOd]
  | [a] => simp [a296_evOd]
  | a :: b :: rest =>
      simp only [a296_evOd, List.length_cons]
      have ih := a304b_evOd_od_length_le_half rest
      omega

/-- The even half of `a296_evOd l` has at most half the list's length (rounded up). -/
theorem a304b_evOd_ev_length_le_half (l : List Bool) :
    (a296_evOd l).1.length ≤ (l.length + 1) / 2 := by
  match l with
  | [] => simp [a296_evOd]
  | [a] => simp [a296_evOd]
  | a :: b :: rest =>
      simp only [a296_evOd, List.length_cons]
      have ih := a304b_evOd_ev_length_le_half rest
      omega

/-- `a296_evOd` on an 8-element prefix is the four even/odd bits interleaved. -/
theorem a304b_evOd_cons_eight (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (rest : List Bool) :
    a296_evOd (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
    (b0 :: b2 :: b4 :: b6 :: (a296_evOd rest).1, b1 :: b3 :: b5 :: b7 :: (a296_evOd rest).2) := by
  simp [a296_evOd]

/-- Appending a bit leaves the first 4 even-index and first 4 odd-index bits
unchanged when the list has length at least 8. -/
theorem a304b_evOd_push_take4 {l : List Bool} (b : Bool) (h : 8 ≤ l.length) :
    ((a296_evOd (l ++ [b])).1).take 4 = ((a296_evOd l).1).take 4 ∧
    ((a296_evOd (l ++ [b])).2).take 4 = ((a296_evOd l).2).take 4 := by
  rcases a304b_exists_cons_eight (l := l) h with ⟨b0,b1,b2,b3,b4,b5,b6,b7,rest,hshape⟩
  rw [hshape]
  simp only [List.cons_append]
  have h1 := a304b_evOd_cons_eight b0 b1 b2 b3 b4 b5 b6 b7 rest
  have h2 := a304b_evOd_cons_eight b0 b1 b2 b3 b4 b5 b6 b7 (rest ++ [b])
  rw [h1, h2]
  constructor <;> rfl

/-- If two lists agree on their first 4 entries, they agree on their first `k`
entries for every `k ≤ 4`. -/
theorem a304b_take_eq_of_take4 {l l' : List Bool} (h : l.take 4 = l'.take 4) (k : Nat) (hk : k ≤ 4) :
    l.take k = l'.take k := by
  have hm : min k 4 = k := Nat.min_eq_left hk
  calc
    l.take k = (l.take 4).take k := by rw [List.take_take, hm]
    _ = (l'.take 4).take k := by rw [h]
    _ = l'.take k := by rw [List.take_take, hm]

/-! ### 4. The automaton run is the first eight bits -/

/-- Generalized fold: folding `a304b_step` over a list from an accumulator of
length at most 8 appends exactly `take (8 - acc.length)` of the list. -/
theorem a304b_foldl_step_general (acc : List Bool) (l : List Bool) (h : acc.length ≤ 8) :
    l.foldl a304b_step acc = acc ++ l.take (8 - acc.length) := by
  induction l generalizing acc with
  | nil => simp
  | cons b t ih =>
      rw [List.foldl_cons]
      by_cases hlt : acc.length < 8
      · have hstep : a304b_step acc b = acc ++ [b] := by
          unfold a304b_step
          simp [hlt]
        rw [hstep]
        have hlen : (acc ++ [b]).length ≤ 8 := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [ih (acc ++ [b]) hlen]
        have hsub : 8 - (acc ++ [b]).length = 8 - acc.length - 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [hsub]
        have hpos : 0 < 8 - acc.length := by omega
        have htake := List.take_cons (α := Bool) (i := 8 - acc.length) (a := b) (l := t) hpos
        rw [htake]
        simp
      · have hstep : a304b_step acc b = acc := by
          unfold a304b_step
          simp [hlt]
        rw [hstep]
        have h8 : 8 - acc.length = 0 := by omega
        rw [ih acc h]
        rw [h8]
        simp

/-- The empty-accumulator fold is exactly `take 8`. -/
theorem a304b_foldl_step_eq_take (l : List Bool) :
    l.foldl a304b_step [] = l.take 8 := by
  have h := a304b_foldl_step_general [] l (by decide)
  simpa using h

/-- **The state after reading `w` is exactly its first eight bits.** -/
theorem a304b_run_eq_take8 {L : Nat} (w : a296_Word L) :
    a304b_run w = (w.toList).take 8 := by
  unfold a304b_run
  exact a304b_foldl_step_eq_take (w.toList)

/-! ### 5. Uniform transport and the match criterion -/

/-- The interleaved row of a word (`ev` = even-index bits, `od` = odd-index bits). -/
def a304b_row {L : Nat} (w : a296_Word L) : Row :=
  ⟨(a296_evOd w.toList).1, (a296_evOd w.toList).2⟩

/-- Uniform match: all four rows equal the same row `p`. -/
def a304b_MatchAtUniform (k : Nat) (p : Row) : Prop :=
  A219.MatchAt (k : Int) p p p p

/-- Decidability of the uniform match. -/
instance a304b_instDecidableMatchAtUniform (k : Nat) (p : Row) :
    Decidable (a304b_MatchAtUniform k p) := by
  unfold a304b_MatchAtUniform
  infer_instance

/-- `a296_toBlock w` is the uniform block `(r, r, r, r)`. -/
theorem a304b_toBlock_eq {L : Nat} (w : a296_Word L) :
    a296_toBlock w = (a304b_row w, a304b_row w, a304b_row w, a304b_row w) := by
  rfl

/-- The half-width-`k` prefix of the transported block is the uniform block of
the prefix row `(ev[:k], od[:k])`. -/
theorem a304b_prefBlock_uniform {L : Nat} (w : a296_Word L) (k : Nat) :
    A243.prefBlock (a296_toBlock w) k =
      (A234.pref (a304b_row w) k, A234.pref (a304b_row w) k,
       A234.pref (a304b_row w) k, A234.pref (a304b_row w) k) := by
  simp [A243.prefBlock, a304b_toBlock_eq]

/-- `a296_prefixMatchedDec k w` is the uniform-match decision on the prefix row. -/
theorem a304b_prefixMatchedDec_iff_uniform {L : Nat} (w : a296_Word L) (k : Nat) :
    a296_prefixMatchedDec k w = decide (a304b_MatchAtUniform k (A234.pref (a304b_row w) k)) := by
  unfold a296_prefixMatchedDec a304b_MatchAtUniform
  rw [a304b_prefBlock_uniform]

/-- **The uniform match criterion.**  `MatchAt k (p,p,p,p)` holds exactly when
`p` has half-width `k` and its two halves carry the same number of black cells
that together total `k`. -/
theorem a304b_matchAt_uniform_iff (p : Row) (k : Nat) :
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
theorem a304b_matchAt_uniform_odd_impossible {m : Nat} (p : Row) (k : Nat)
    (hk : k = 2 * m + 1) :
    ¬ A219.MatchAt (k : Int) p p p p := by
  intro h
  have hc := (a304b_matchAt_uniform_iff p k).mp h
  have h2 : 2 * A219.cnt p.ev = k := by omega
  rw [hk] at h2
  omega

/-! ### 6. Bit-level connection of the two forbidden patterns -/

/-- The width-2 prefix row for four bits: `ev = [b0, b2]`, `od = [b1, b3]`. -/
def a304b_row2 (b0 b1 b2 b3 : Bool) : Row := ⟨[b0, b2], [b1, b3]⟩

/-- The width-4 prefix row for eight bits. -/
def a304b_row4 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Row :=
  ⟨[b0, b2, b4, b6], [b1, b3, b5, b7]⟩

/-- A two-bit list has exactly one black cell iff the two bits differ. -/
theorem a304b_cnt_pair_eq_one {a b : Bool} :
    A219.cnt [a, b] = 1 ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- The uniform width-2 match on `⟨[b0,b2],[b1,b3]⟩` is exactly the two-xor
pattern `b0 ≠ b2 ∧ b1 ≠ b3`. -/
theorem a304b_matchAt_uniform_two_iff (b0 b1 b2 b3 : Bool) :
    a304b_MatchAtUniform 2 (a304b_row2 b0 b1 b2 b3) ↔ (b0 ≠ b2) ∧ (b1 ≠ b3) := by
  unfold a304b_MatchAtUniform
  rw [a304b_matchAt_uniform_iff]
  simp only [a304b_row2]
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
    exact ⟨(a304b_cnt_pair_eq_one).mp hc0, (a304b_cnt_pair_eq_one).mp hc1⟩
  · intro h
    rcases h with ⟨h0, h1⟩
    have hc0 : A219.cnt [b0, b2] = 1 := (a304b_cnt_pair_eq_one).mpr h0
    have hc1 : A219.cnt [b1, b3] = 1 := (a304b_cnt_pair_eq_one).mpr h1
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> omega

/-- The uniform width-4 match on the eight-bit row is exactly "each parity half
carries two black cells". -/
theorem a304b_matchAt_uniform_four_iff (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    a304b_MatchAtUniform 4 (a304b_row4 b0 b1 b2 b3 b4 b5 b6 b7) ↔
      (A219.cnt [b0, b2, b4, b6] = 2) ∧ (A219.cnt [b1, b3, b5, b7] = 2) := by
  unfold a304b_MatchAtUniform
  rw [a304b_matchAt_uniform_iff]
  simp only [a304b_row4]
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
theorem a304b_pref_row_eq_row2 {L : Nat} (w : a296_Word L) (b0 b1 b2 b3 : Bool)
    (hshape : w.toList = b0 :: b1 :: b2 :: b3 :: rest) :
    A234.pref (a304b_row w) 2 = a304b_row2 b0 b1 b2 b3 := by
  unfold a304b_row A234.pref a304b_row2
  rw [hshape]
  simp [a296_evOd]

/-- The width-4 prefix row of a word is the eight-bit row, once the first eight
bits are known. -/
theorem a304b_pref_row_eq_row4 {L : Nat} (w : a296_Word L)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
    (hshape : w.toList = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) :
    A234.pref (a304b_row w) 4 = a304b_row4 b0 b1 b2 b3 b4 b5 b6 b7 := by
  unfold a304b_row A234.pref a304b_row4
  rw [hshape]
  have h := a304b_evOd_cons_eight b0 b1 b2 b3 b4 b5 b6 b7 rest
  rw [h]
  simp

/-- The width-2 matched-prefix predicate is false on lists shorter than 4. -/
theorem a304b_match2List_eq_false_of_lt4 {l : List Bool} (h : l.length < 4) :
    a304b_match2List l = false := by
  unfold a304b_match2List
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
theorem a304b_match4List_eq_false_of_lt8 {l : List Bool} (h : l.length < 8) :
    a304b_match4List l = false := by
  unfold a304b_match4List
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

/-- `decide` respects `↔` (a small congruence lemma, no `Classical.choice`). -/
theorem a304b_decide_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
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

/-- For words of length `< 4` the width-2 prefix is never matched. -/
theorem a304b_not_matchAt_uniform_two_of_lt4 {L : Nat} (w : a296_Word L) (hL : L < 4) :
    ¬ a304b_MatchAtUniform 2 (A234.pref (a304b_row w) 2) := by
  intro hm
  have hc := (a304b_matchAt_uniform_iff (A234.pref (a304b_row w) 2) 2).mp hm
  rcases hc with ⟨_, hod, _, _⟩
  unfold A234.pref a304b_row at hod
  rw [List.length_take] at hod
  have hlen : w.toList.length = L := a304b_toList_length w
  have hb := a304b_evOd_od_length_le_half (w.toList)
  rw [hlen] at hb
  have hdiv : L / 2 < 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)
  have hmin : min 2 ((a296_evOd (w.toList)).2.length) = (a296_evOd (w.toList)).2.length := by
    apply Nat.min_eq_right
    omega
  rw [hmin] at hod
  omega

/-- For words of length `< 8` the width-4 prefix is never matched. -/
theorem a304b_not_matchAt_uniform_four_of_lt8 {L : Nat} (w : a296_Word L) (hL : L < 8) :
    ¬ a304b_MatchAtUniform 4 (A234.pref (a304b_row w) 4) := by
  intro hm
  have hc := (a304b_matchAt_uniform_iff (A234.pref (a304b_row w) 4) 4).mp hm
  rcases hc with ⟨_, hod, _, _⟩
  unfold A234.pref a304b_row at hod
  rw [List.length_take] at hod
  have hlen : w.toList.length = L := a304b_toList_length w
  have hb := a304b_evOd_od_length_le_half (w.toList)
  rw [hlen] at hb
  have hdiv : L / 2 < 4 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)
  have hmin : min 4 ((a296_evOd (w.toList)).2.length) = (a296_evOd (w.toList)).2.length := by
    apply Nat.min_eq_right
    omega
  rw [hmin] at hod
  omega

/-- **The width-2 bit pattern is exactly `a296_prefixMatchedDec 2`.** -/
theorem a304b_match2_eq_prefixMatched {L : Nat} (w : a296_Word L) :
    a304b_match2 w = a296_prefixMatchedDec 2 w := by
  by_cases hL : 4 ≤ L
  · have hlen : w.toList.length = L := a304b_toList_length w
    rcases a304b_exists_cons_four (l := w.toList) (by omega) with ⟨b0, b1, b2, b3, rest, hshape⟩
    unfold a304b_match2 a304b_match2List
    rw [hshape]
    rw [show (b0 :: b1 :: b2 :: b3 :: rest).take 4 = [b0, b1, b2, b3] by rfl]
    rw [a304b_prefixMatchedDec_iff_uniform w 2]
    rw [a304b_pref_row_eq_row2 w b0 b1 b2 b3 hshape]
    unfold a304b_k2_matched
    rw [show decide (a304b_MatchAtUniform 2 (a304b_row2 b0 b1 b2 b3)) = decide (b0 ≠ b2 ∧ b1 ≠ b3) by
          exact a304b_decide_congr (a304b_matchAt_uniform_two_iff b0 b1 b2 b3)]
  · have hlt : L < 4 := by omega
    have hm : a304b_match2 w = false := by
      unfold a304b_match2
      exact a304b_match2List_eq_false_of_lt4 (by
        have hlen : w.toList.length = L := a304b_toList_length w
        omega)
    rw [hm]
    rw [a304b_prefixMatchedDec_iff_uniform w 2]
    symm
    rw [decide_eq_false_iff_not]
    exact a304b_not_matchAt_uniform_two_of_lt4 w hlt

/-- **The width-4 bit pattern is exactly `a296_prefixMatchedDec 4`.** -/
theorem a304b_match4_eq_prefixMatched {L : Nat} (w : a296_Word L) :
    a304b_match4 w = a296_prefixMatchedDec 4 w := by
  by_cases hL : 8 ≤ L
  · have hlen : w.toList.length = L := a304b_toList_length w
    rcases a304b_exists_cons_eight (l := w.toList) (by omega) with ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hshape⟩
    unfold a304b_match4 a304b_match4List
    rw [hshape]
    rw [show (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).take 8 = [b0, b1, b2, b3, b4, b5, b6, b7] by rfl]
    rw [a304b_prefixMatchedDec_iff_uniform w 4]
    rw [a304b_pref_row_eq_row4 w b0 b1 b2 b3 b4 b5 b6 b7 hshape]
    unfold a304b_k4_matched
    rw [show decide (a304b_MatchAtUniform 4 (a304b_row4 b0 b1 b2 b3 b4 b5 b6 b7)) =
        decide (A219.cnt [b0, b2, b4, b6] = 2 ∧ A219.cnt [b1, b3, b5, b7] = 2) by
          exact a304b_decide_congr (a304b_matchAt_uniform_four_iff b0 b1 b2 b3 b4 b5 b6 b7)]
  · have hlt : L < 8 := by omega
    have hm : a304b_match4 w = false := by
      unfold a304b_match4
      exact a304b_match4List_eq_false_of_lt8 (by
        have hlen : w.toList.length = L := a304b_toList_length w
        omega)
    rw [hm]
    rw [a304b_prefixMatchedDec_iff_uniform w 4]
    symm
    rw [decide_eq_false_iff_not]
    exact a304b_not_matchAt_uniform_four_of_lt8 w hlt

/-- The four `MatchAt` arguments of a prefix are the same row `pref (row w) k`. -/
theorem a304b_prefBlock_matchAt_iff {L : Nat} (w : a296_Word L) (k : Nat) :
    A219.MatchAt (k : Int) (A243.prefBlock (a296_toBlock w) k).1
        (A243.prefBlock (a296_toBlock w) k).2.1
        (A243.prefBlock (a296_toBlock w) k).2.2.1
        (A243.prefBlock (a296_toBlock w) k).2.2.2 ↔
      a304b_MatchAtUniform k (A234.pref (a304b_row w) k) := by
  unfold a304b_MatchAtUniform
  rw [a304b_prefBlock_uniform]

/-- **Cut-freeness below 5 ⟺ no uniform matched prefix.** -/
theorem a304b_cutFree_iff_no_uniform_match {L : Nat} (w : a296_Word L) :
    a296_cutFreeBelowDec 5 w = true ↔
      ∀ k : Nat, 1 ≤ k → k < 5 → ¬ a304b_MatchAtUniform k (A234.pref (a304b_row w) k) := by
  rw [a296_cutFreeBelowDec_iff 5 w]
  unfold A295.CutFreeBelow
  constructor
  · intro h k h1 hk hm
    exact h k h1 hk ((a304b_prefBlock_matchAt_iff w k).mpr hm)
  · intro h k h1 hk hm
    exact h k h1 hk ((a304b_prefBlock_matchAt_iff w k).mp hm)

/-- `Bool` equality from equality of truth. -/
theorem a304b_bool_eq_of_iff_true {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

/-- `!b = true ⟺ b = false`. -/
theorem a304b_bnot_eq_true {b : Bool} : (!b) = true ↔ b = false := by
  cases b <;> decide

/-- Cut-freeness below 5 ⟺ no width-2 and no width-4 match (odd widths never match). -/
theorem a304b_cutFreeBelowDec_five_eq_true_iff {L : Nat} (w : a296_Word L) :
    a296_cutFreeBelowDec 5 w = true ↔
      (!(a296_prefixMatchedDec 2 w) && !(a296_prefixMatchedDec 4 w)) = true := by
  rw [a304b_cutFree_iff_no_uniform_match w]
  rw [Bool.and_eq_true, a304b_bnot_eq_true, a304b_bnot_eq_true]
  constructor
  · intro h
    constructor
    · rw [a304b_prefixMatchedDec_iff_uniform w 2, decide_eq_false_iff_not]
      exact h 2 (by decide) (by decide)
    · rw [a304b_prefixMatchedDec_iff_uniform w 4, decide_eq_false_iff_not]
      exact h 4 (by decide) (by decide)
  · intro h k h1 hk
    rcases h with ⟨h2, h4⟩
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · simpa [a304b_MatchAtUniform] using
        a304b_matchAt_uniform_odd_impossible (m := 0) (A234.pref (a304b_row w) 1) 1 (by decide)
    · intro hm2
      have hd : a296_prefixMatchedDec 2 w = true := by
        rw [a304b_prefixMatchedDec_iff_uniform w 2]
        exact decide_eq_true_iff.mpr hm2
      rw [hd] at h2
      contradiction
    · simpa [a304b_MatchAtUniform] using
        a304b_matchAt_uniform_odd_impossible (m := 1) (A234.pref (a304b_row w) 3) 3 (by decide)
    · intro hm4
      have hd : a296_prefixMatchedDec 4 w = true := by
        rw [a304b_prefixMatchedDec_iff_uniform w 4]
        exact decide_eq_true_iff.mpr hm4
      rw [hd] at h4
      contradiction

/-- **`CutFreeBelow 5` collapses to "no width-2 and no width-4 match"** (Bool equality). -/
theorem a304b_cutFreeBelowDec_five_eq {L : Nat} (w : a296_Word L) :
    a296_cutFreeBelowDec 5 w = (!(a296_prefixMatchedDec 2 w) && !(a296_prefixMatchedDec 4 w)) := by
  exact a304b_bool_eq_of_iff_true (a304b_cutFreeBelowDec_five_eq_true_iff w)

/-- **The two-pattern decision is exactly `a296_cutFreeBelowDec 5`.** -/
theorem a304b_cutFreeDec_eq_cutFreeBelowDec {L : Nat} (w : a296_Word L) :
    a304b_cutFreeDec w = a296_cutFreeBelowDec 5 w := by
  unfold a304b_cutFreeDec
  rw [a304b_match2_eq_prefixMatched w, a304b_match4_eq_prefixMatched w]
  exact (a304b_cutFreeBelowDec_five_eq w).symm

/-! ### 7. The automaton recognises exactly the cut-free decision -/

/-- The width-2 predicate on the run state is the width-2 predicate on the word. -/
theorem a304b_match2List_run_eq {L : Nat} (w : a296_Word L) :
    a304b_match2List (a304b_run w) = a304b_match2List (w.toList) := by
  unfold a304b_match2List
  rw [a304b_run_eq_take8]
  rw [List.take_take]
  simp

/-- The width-4 predicate on the run state is the width-4 predicate on the word. -/
theorem a304b_match4List_run_eq {L : Nat} (w : a296_Word L) :
    a304b_match4List (a304b_run w) = a304b_match4List (w.toList) := by
  unfold a304b_match4List
  rw [a304b_run_eq_take8]
  rw [List.take_take]
  simp

/-- Accepting the run state is the two-pattern decision. -/
theorem a304b_acceptPrefix_run_eq_cutFreeDec {L : Nat} (w : a296_Word L) :
    a304b_acceptPrefix (a304b_run w) = a304b_cutFreeDec w := by
  unfold a304b_acceptPrefix a304b_cutFreeDec a304b_match2 a304b_match4
  rw [a304b_match2List_run_eq w, a304b_match4List_run_eq w]

/-- **The finite-state representation.**  The bounded-prefix automaton accepts
`w` exactly when `a296_cutFreeBelowDec 5 w` holds. -/
theorem a304b_automaton_eq_cutFree {L : Nat} (w : a296_Word L) :
    a304b_acceptPrefix (a304b_run w) = a296_cutFreeBelowDec 5 w := by
  rw [a304b_acceptPrefix_run_eq_cutFreeDec]
  exact a304b_cutFreeDec_eq_cutFreeBelowDec w

/-! ### 8. Append-invariance for `L ≥ 8` and the collapse recurrence -/

/-- The half-width-`k` prefix of the transported block is unchanged by appending
a bit, for `L ≥ 8` and `k ≤ 4`. -/
theorem a304b_prefBlock_push {L : Nat} (w : a296_Word L) (b : Bool) (hL : 8 ≤ L) (k : Nat) (hk : k ≤ 4) :
    A243.prefBlock (a296_toBlock (w.push b)) k = A243.prefBlock (a296_toBlock w) k := by
  rw [a304b_toBlock_eq (w.push b), a304b_toBlock_eq w]
  unfold A243.prefBlock a304b_row A234.pref
  rw [a304b_toList_push]
  have hlen : w.toList.length = L := a304b_toList_length w
  have h4 := a304b_evOd_push_take4 (l := w.toList) b (by omega)
  have hev := a304b_take_eq_of_take4 h4.1 k hk
  have hod := a304b_take_eq_of_take4 h4.2 k hk
  simp [hev, hod]

/-- `a296_prefixMatchedDec k` is unchanged by appending a bit, for `L ≥ 8`, `k ≤ 4`. -/
theorem a304b_prefixMatchedDec_push {L : Nat} (w : a296_Word L) (b : Bool) (hL : 8 ≤ L) (k : Nat) (hk : k ≤ 4) :
    a296_prefixMatchedDec k (w.push b) = a296_prefixMatchedDec k w := by
  unfold a296_prefixMatchedDec
  rw [a304b_prefBlock_push w b hL k hk]

/-- `a296_cutFreeBelowDec 5` is unchanged by appending a bit, for `L ≥ 8`. -/
theorem a304b_cutFreeBelowDec_push {L : Nat} (w : a296_Word L) (b : Bool) (hL : 8 ≤ L) :
    a296_cutFreeBelowDec 5 (w.push b) = a296_cutFreeBelowDec 5 w := by
  unfold a296_cutFreeBelowDec
  rw [show List.range 5 = [0, 1, 2, 3, 4] by rfl]
  have h1 := a304b_prefixMatchedDec_push w b hL 1 (by decide)
  have h2 := a304b_prefixMatchedDec_push w b hL 2 (by decide)
  have h3 := a304b_prefixMatchedDec_push w b hL 3 (by decide)
  have h4 := a304b_prefixMatchedDec_push w b hL 4 (by decide)
  simp [h1, h2, h3, h4]

/-- Doubling lemma for the cut-free census below 5, valid for `L ≥ 8`. -/
theorem a304b_countP_double_cutFree {L : Nat} (hL : 8 ≤ L) :
    (a296_allWords (L + 1)).countP (a296_cutFreeBelowDec 5) = 2 * (a296_allWords L).countP (a296_cutFreeBelowDec 5) := by
  rw [show a296_allWords (L + 1) =
      (a296_allWords L).map (fun t => t.push false) ++ (a296_allWords L).map (fun t => t.push true) by rfl]
  rw [List.countP_append, List.countP_map, List.countP_map]
  have hf : (a296_allWords L).countP (a296_cutFreeBelowDec 5 ∘ fun t => t.push false) =
      (a296_allWords L).countP (a296_cutFreeBelowDec 5) := by
    apply List.countP_congr
    intro w hw
    constructor <;> intro h
    · simpa [a304b_cutFreeBelowDec_push w false hL] using h
    · simpa [a304b_cutFreeBelowDec_push w false hL] using h
  have ht : (a296_allWords L).countP (a296_cutFreeBelowDec 5 ∘ fun t => t.push true) =
      (a296_allWords L).countP (a296_cutFreeBelowDec 5) := by
    apply List.countP_congr
    intro w hw
    constructor <;> intro h
    · simpa [a304b_cutFreeBelowDec_push w true hL] using h
    · simpa [a304b_cutFreeBelowDec_push w true hL] using h
  rw [hf, ht]
  omega

/-- **The collapse recurrence (transfer matrix).**  For `L ≥ 8`,
`|cutFreeList 5 (L+1)| = 2 · |cutFreeList 5 L|`. -/
theorem a304b_transfer_doubling (L : Nat) (hL : 8 ≤ L) :
    (a296_cutFreeList 5 (L + 1)).length = 2 * (a296_cutFreeList 5 L).length := by
  rw [a296_cutFreeList_length_eq_countP, a296_cutFreeList_length_eq_countP]
  exact a304b_countP_double_cutFree hL

/-! ### 9. Base census points (kernel `decide`, at most 256 words each) -/

set_option maxRecDepth 5000 in
theorem a304b_count_L0 : (a296_cutFreeList 5 0).length = 1 := by
  rw [a296_cutFreeList_length_eq_countP]
  decide

set_option maxRecDepth 5000 in
theorem a304b_count_L1 : (a296_cutFreeList 5 1).length = 2 := by
  rw [a296_cutFreeList_length_eq_countP]
  decide

set_option maxRecDepth 5000 in
theorem a304b_count_L2 : (a296_cutFreeList 5 2).length = 4 := by
  rw [a296_cutFreeList_length_eq_countP]
  decide

set_option maxRecDepth 5000 in
theorem a304b_count_L3 : (a296_cutFreeList 5 3).length = 8 := by
  rw [a296_cutFreeList_length_eq_countP]
  decide

set_option maxRecDepth 5000 in
theorem a304b_count_L4 : (a296_cutFreeList 5 4).length = 12 := by
  rw [a296_cutFreeList_length_eq_countP]
  decide

set_option maxRecDepth 5000 in
theorem a304b_count_L5 : (a296_cutFreeList 5 5).length = 24 := by
  rw [a296_cutFreeList_length_eq_countP]
  decide

set_option maxRecDepth 5000 in
theorem a304b_count_L6 : (a296_cutFreeList 5 6).length = 48 := by
  rw [a296_cutFreeList_length_eq_countP]
  decide

set_option maxRecDepth 5000 in
theorem a304b_count_L7 : (a296_cutFreeList 5 7).length = 96 := by
  rw [a296_cutFreeList_length_eq_countP]
  decide

set_option maxRecDepth 5000 in
theorem a304b_count_L8 : (a296_cutFreeList 5 8).length = 172 := by
  rw [a296_cutFreeList_length_eq_countP]
  decide

/-! ### 10. Closed form, break points, and the state/window numbers -/

/-- **The exact plateau from `L ≥ 8`.**  `|cutFreeList 5 L| = 172 · 2^(L-8)`. -/
theorem a304b_count_from_eight (L : Nat) (hL : 8 ≤ L) :
    (a296_cutFreeList 5 L).length = 172 * 2 ^ (L - 8) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction m with
  | zero => simp [a304b_count_L8]
  | succ m ih =>
      have hge : 8 ≤ 8 + m := by omega
      rw [show 8 + (m + 1) = (8 + m) + 1 by omega]
      rw [a304b_transfer_doubling (8 + m) hge]
      rw [ih hge]
      rw [show 8 + m + 1 - 8 = (8 + m - 8) + 1 by omega]
      rw [Nat.pow_succ]
      ac_rfl

/-- Doubling holds at `6 → 7` (`96 = 2 · 48`). -/
theorem a304b_doubling_holds_six_to_seven :
    (a296_cutFreeList 5 7).length = 2 * (a296_cutFreeList 5 6).length := by
  rw [a304b_count_L7, a304b_count_L6]

/-- **Break at `L = 3`.**  The `k = 2` gate first prunes at the 4th bit:
`12 < 2 · 8`. -/
theorem a304b_break_at_three :
    (a296_cutFreeList 5 4).length < 2 * (a296_cutFreeList 5 3).length := by
  rw [a304b_count_L4, a304b_count_L3]
  decide

/-- **Break at `L = 7`.**  The `k = 4` gate first prunes at the 8th bit:
`172 < 2 · 96`. -/
theorem a304b_break_at_seven :
    (a296_cutFreeList 5 8).length < 2 * (a296_cutFreeList 5 7).length := by
  rw [a304b_count_L8, a304b_count_L7]
  decide

/-- **Live-state counts per depth.**  The reachable (live) prefixes of length
`0..8` are `[1,2,4,8,12,24,48,96,172]`; the length-8 layer has 172 states. -/
theorem a304b_live_state_counts :
    (List.range 9).map (fun n => (a296_cutFreeList 5 n).length) = [1, 2, 4, 8, 12, 24, 48, 96, 172] := by
  rw [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] by rfl]
  change [(a296_cutFreeList 5 0).length, (a296_cutFreeList 5 1).length,
    (a296_cutFreeList 5 2).length, (a296_cutFreeList 5 3).length,
    (a296_cutFreeList 5 4).length, (a296_cutFreeList 5 5).length,
    (a296_cutFreeList 5 6).length, (a296_cutFreeList 5 7).length,
    (a296_cutFreeList 5 8).length] = [1, 2, 4, 8, 12, 24, 48, 96, 172]
  rw [a304b_count_L0, a304b_count_L1, a304b_count_L2, a304b_count_L3,
    a304b_count_L4, a304b_count_L5, a304b_count_L6, a304b_count_L7, a304b_count_L8]

/-- **Total number of live states: 367.** -/
theorem a304b_total_live_states :
    ((List.range 9).map (fun n => (a296_cutFreeList 5 n).length)).sum = 367 := by
  rw [a304b_live_state_counts]
  decide

/-! ### 11. Explicit witnesses -/

/-- **Zero-axiom inhabitation.**  There is an explicit length-8 word whose
automaton state is the all-`false` 8-bit prefix. -/
theorem a304b_run_inhabited :
    ∃ w : a296_Word 8, a304b_run w = [false, false, false, false, false, false, false, false] := by
  refine ⟨#v[false, false, false, false, false, false, false, false], ?_⟩
  rfl

/-- The all-`false` 8-bit prefix is accepted by the automaton. -/
theorem a304b_acceptPrefix_allFalse :
    a304b_acceptPrefix [false, false, false, false, false, false, false, false] = true := by
  rfl

/-- The all-`false` length-8 word is cut-free (explicit witness in the census). -/
theorem a304b_cutFree_witness_L8 :
    ∃ w : a296_Word 8, w ∈ a296_cutFreeList 5 8 := by
  refine ⟨#v[false, false, false, false, false, false, false, false], ?_⟩
  rw [a296_mem_cutFreeList]
  exact (a296_cutFreeBelowDec_iff 5 (#v[false, false, false, false, false, false, false, false])).mp (by decide)

/-! ### 12. What this does NOT license -/

/-!
  * No `C < 2` counting law over any richer word→block map is claimed: the
    uniform transport `a296_toBlock` has exact growth rate 2 from `L ≥ 8`
    (`a304b_count_from_eight`), so a `C < 2` law for THIS transport is false.
  * No trajectory or density-of-states conclusion about the ant is made; all
    statements are closed-block combinatorics over the uniform transport.
  * The window length `w = 8` is proved constant (independent of `L`), so this
    is a positive SFT-style result, NOT a negative one; no `¬ ∃ w` statement
    is asserted (or needed) here.
  * The reachable-state count `367` and length-8 layer `172` are counts of
    *prefixes*, not of a two-sided subshift (the forbidden patterns are
    anchored at the start of the word).
-/

/-- **DISCLAIMED / NOT ASSERTED** `def : Prop`: the general `C < 2` counting law
this file does NOT license (and which, for the uniform transport, is false).
Listed separately; never asserted. -/
def a304b_C_lt_2_not_licensed : Prop :=
  ∃ (a b : Nat), b > 0 ∧ a < 2 * b ∧
    ∀ (n L : Nat), (a296_cutFreeList n L).length * b ^ L ≤ a ^ L

end LangtonsAnt.A304b

/-! ### 13. Axiom audit (one line per theorem above) -/

set_option format.width 200

#print axioms LangtonsAnt.A304b.a304b_exists_cons_four
#print axioms LangtonsAnt.A304b.a304b_exists_cons_eight
#print axioms LangtonsAnt.A304b.a304b_toList_length
#print axioms LangtonsAnt.A304b.a304b_toList_push
#print axioms LangtonsAnt.A304b.a304b_evOd_od_length_le_half
#print axioms LangtonsAnt.A304b.a304b_evOd_ev_length_le_half
#print axioms LangtonsAnt.A304b.a304b_evOd_cons_eight
#print axioms LangtonsAnt.A304b.a304b_evOd_push_take4
#print axioms LangtonsAnt.A304b.a304b_take_eq_of_take4
#print axioms LangtonsAnt.A304b.a304b_foldl_step_general
#print axioms LangtonsAnt.A304b.a304b_foldl_step_eq_take
#print axioms LangtonsAnt.A304b.a304b_run_eq_take8
#print axioms LangtonsAnt.A304b.a304b_toBlock_eq
#print axioms LangtonsAnt.A304b.a304b_prefBlock_uniform
#print axioms LangtonsAnt.A304b.a304b_prefixMatchedDec_iff_uniform
#print axioms LangtonsAnt.A304b.a304b_matchAt_uniform_iff
#print axioms LangtonsAnt.A304b.a304b_matchAt_uniform_odd_impossible
#print axioms LangtonsAnt.A304b.a304b_cnt_pair_eq_one
#print axioms LangtonsAnt.A304b.a304b_matchAt_uniform_two_iff
#print axioms LangtonsAnt.A304b.a304b_matchAt_uniform_four_iff
#print axioms LangtonsAnt.A304b.a304b_pref_row_eq_row2
#print axioms LangtonsAnt.A304b.a304b_pref_row_eq_row4
#print axioms LangtonsAnt.A304b.a304b_match2List_eq_false_of_lt4
#print axioms LangtonsAnt.A304b.a304b_match4List_eq_false_of_lt8
#print axioms LangtonsAnt.A304b.a304b_decide_congr
#print axioms LangtonsAnt.A304b.a304b_not_matchAt_uniform_two_of_lt4
#print axioms LangtonsAnt.A304b.a304b_not_matchAt_uniform_four_of_lt8
#print axioms LangtonsAnt.A304b.a304b_match2_eq_prefixMatched
#print axioms LangtonsAnt.A304b.a304b_match4_eq_prefixMatched
#print axioms LangtonsAnt.A304b.a304b_prefBlock_matchAt_iff
#print axioms LangtonsAnt.A304b.a304b_cutFree_iff_no_uniform_match
#print axioms LangtonsAnt.A304b.a304b_bool_eq_of_iff_true
#print axioms LangtonsAnt.A304b.a304b_bnot_eq_true
#print axioms LangtonsAnt.A304b.a304b_cutFreeBelowDec_five_eq_true_iff
#print axioms LangtonsAnt.A304b.a304b_cutFreeBelowDec_five_eq
#print axioms LangtonsAnt.A304b.a304b_cutFreeDec_eq_cutFreeBelowDec
#print axioms LangtonsAnt.A304b.a304b_match2List_run_eq
#print axioms LangtonsAnt.A304b.a304b_match4List_run_eq
#print axioms LangtonsAnt.A304b.a304b_acceptPrefix_run_eq_cutFreeDec
#print axioms LangtonsAnt.A304b.a304b_automaton_eq_cutFree
#print axioms LangtonsAnt.A304b.a304b_prefBlock_push
#print axioms LangtonsAnt.A304b.a304b_prefixMatchedDec_push
#print axioms LangtonsAnt.A304b.a304b_cutFreeBelowDec_push
#print axioms LangtonsAnt.A304b.a304b_countP_double_cutFree
#print axioms LangtonsAnt.A304b.a304b_transfer_doubling
#print axioms LangtonsAnt.A304b.a304b_count_L0
#print axioms LangtonsAnt.A304b.a304b_count_L1
#print axioms LangtonsAnt.A304b.a304b_count_L2
#print axioms LangtonsAnt.A304b.a304b_count_L3
#print axioms LangtonsAnt.A304b.a304b_count_L4
#print axioms LangtonsAnt.A304b.a304b_count_L5
#print axioms LangtonsAnt.A304b.a304b_count_L6
#print axioms LangtonsAnt.A304b.a304b_count_L7
#print axioms LangtonsAnt.A304b.a304b_count_L8
#print axioms LangtonsAnt.A304b.a304b_count_from_eight
#print axioms LangtonsAnt.A304b.a304b_doubling_holds_six_to_seven
#print axioms LangtonsAnt.A304b.a304b_break_at_three
#print axioms LangtonsAnt.A304b.a304b_break_at_seven
#print axioms LangtonsAnt.A304b.a304b_live_state_counts
#print axioms LangtonsAnt.A304b.a304b_total_live_states
#print axioms LangtonsAnt.A304b.a304b_run_inhabited
#print axioms LangtonsAnt.A304b.a304b_acceptPrefix_allFalse
#print axioms LangtonsAnt.A304b.a304b_cutFree_witness_L8
