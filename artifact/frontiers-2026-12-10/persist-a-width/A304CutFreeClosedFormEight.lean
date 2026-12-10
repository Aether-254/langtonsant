import A297CutFreeDensityThreePoints

/-!
  A304CutFreeClosedFormEight — Front A, round 34, lane P1 (single owned file).

  THE EXACT-DOUBLING BIJECTION AND THE CLOSED FORM `43 · 2^(L-6)` for the
  `n = 5` cut-free census under the uniform transport `a296_toBlock`
  (interleave even/odd columns into one row, replicate the row four times).

  MAIN THEOREM (kernel, `∀ L ≥ 8`, not a finite list of points):

      ∀ L, 8 ≤ L → |cutFreeList 5 (L+1)| = 2 · |cutFreeList 5 L|,

  proved by an EXPLICIT BIJECTION / DECOMPOSITION at the `List` level, not by
  a large `decide` enumeration of long words.  The bijection is the
  "append a last bit" pair

      extend : a296_Word L × Bool → a296_Word (L+1),  extend (w, b) = w.push b
      pop    : a296_Word (L+1) → a296_Word L × Bool,  pop w = (w.pop, w.back)

  which is a genuine two-sided inverse (`a304_pop_extend`, `a304_extend_pop`,
  `a304_extend_injective`, `a304_extend_surjective`).  The structural fact that
  makes the bijection land on the cut-free subset is append-invariance: for
  `L ≥ 8` the cut-free decision below 5 depends only on the first 8 bits, so

      a296_cutFreeBelowDec 5 (w.push b) = a296_cutFreeBelowDec 5 w.

  Hence (the exact decomposition, `a304_cutFreeList_succ_eq`)

      a296_cutFreeList 5 (L+1)
        = (a296_cutFreeList 5 L).map (·.push false)
          ++ (a296_cutFreeList 5 L).map (·.push true),

  and the doubling is a pure `List.length` computation over that disjoint union.
  From the recurrence and the base `L = 8` census `172` (A297), induction gives
  the closed form

      |cutFreeList 5 L| = 43 · 2^(L-6)   (equivalently 172 · 2^(L-8)),  L ≥ 8.

  WHY `+1` WORKS HERE (and does not in general).  The doubling `(L+1)` is exact
  because the width window is `{1,2,3,4}`: once `L ≥ 8` both parity halves have
  at least 4 bits and the extra bit is a *free suffix* that never enters the
  width-2 / width-4 prefix conditions.  (The single failure point `7 → 8`,
  `172 ≠ 2·96`, is A302's `a302_doubling_breaks_at_seven`; it is the step where
  the width-4 condition first becomes live, so it is NOT covered by — and does
  not contradict — the `L ≥ 8` recurrence.)

  TRUST BOUNDARY.  Everything here is closed-block combinatorics over the
  uniform transport `a296_toBlock`; no trajectory assertion about the ant is
  made, no `C < 2` counting law is claimed, and the `43/64` plateau is a
  uniform-transport statement only (the rich word→block map is untouched).

  TIER: KERNEL.  Every `theorem` below is printed; `#print axioms` reports at
  most `[propext, Quot.sound]` (no `sorry`, no custom `axiom`, no
  `native_decide`, no `Lean.ofReduceBool`, no `Classical.choice`, no
  `Lean.trustCompiler`).  The `decide` leaves are: the base `L = 8` census
  cross-check (256 words) and single-word witnesses.
-/

namespace LangtonsAnt.A304

open A219
open A234
open A243
open LangtonsAnt
open LangtonsAnt.A295
open LangtonsAnt.A296
open LangtonsAnt.A297

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### 1. Structural list/vector helpers -/

/-- A list of length at least 8 begins with eight explicit elements. -/
theorem a304_exists_cons_eight {l : List α} (h : 8 ≤ l.length) :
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
#print axioms LangtonsAnt.A304.a304_exists_cons_eight

/-- `Vector.toList` has the vector's length. -/
theorem a304_toList_length {L : Nat} (w : a296_Word L) : w.toList.length = L := by
  unfold Vector.toList
  rw [Array.length_toList, Vector.size_toArray]
#print axioms LangtonsAnt.A304.a304_toList_length

/-- Pushing a bit appends it to the list. -/
theorem a304_toList_push {L : Nat} (w : a296_Word L) (b : Bool) :
    (w.push b).toList = w.toList ++ [b] := by
  unfold Vector.toList Vector.push
  rw [Array.toList_push]
#print axioms LangtonsAnt.A304.a304_toList_push

/-! ### 2. The explicit bijection `a296_Word (L+1) ≃ a296_Word L × Bool` -/

/-- The forward map: extend a length-`L` word by a last bit. -/
def a304_extend {L : Nat} (w : a296_Word L) (b : Bool) : a296_Word (L + 1) :=
  w.push b

/-- The inverse map: pop the last bit and return `(prefix, last bit)`. -/
def a304_pop {L : Nat} (w : a296_Word (L + 1)) : a296_Word L × Bool :=
  (w.pop, w.back)

/-- Left inverse: popping after extending recovers the pair `(w, b)`. -/
theorem a304_pop_extend {L : Nat} (w : a296_Word L) (b : Bool) :
    a304_pop (a304_extend w b) = (w, b) := by
  unfold a304_pop a304_extend
  apply Prod.ext
  · simp [Vector.pop]
  · rw [Vector.back_eq_getElem]
    simp [Vector.getElem_push_eq]
#print axioms LangtonsAnt.A304.a304_pop_extend

/-- Right inverse: extending the popped word by its last bit recovers the word. -/
theorem a304_extend_pop {L : Nat} (w : a296_Word (L + 1)) :
    a304_extend (a304_pop w).1 (a304_pop w).2 = w := by
  unfold a304_extend a304_pop
  exact Vector.push_pop_back w
#print axioms LangtonsAnt.A304.a304_extend_pop

/-- The extension map is injective: `extend w b = extend w' b'` forces `w = w'`
and `b = b'`. -/
theorem a304_extend_injective {L : Nat} {w w' : a296_Word L} {b b' : Bool}
    (h : a304_extend w b = a304_extend w' b') : w = w' ∧ b = b' := by
  unfold a304_extend at h
  have h' := Vector.push_eq_push.mp h
  exact ⟨h'.2, h'.1⟩
#print axioms LangtonsAnt.A304.a304_extend_injective

/-- The extension map is surjective: every length-`(L+1)` word is the extension
of its pop by its last bit. -/
theorem a304_extend_surjective {L : Nat} (w : a296_Word (L + 1)) :
    ∃ (t : a296_Word L) (b : Bool), w = a304_extend t b := by
  exact ⟨w.pop, w.back, (a304_extend_pop w).symm⟩
#print axioms LangtonsAnt.A304.a304_extend_surjective

/-! ### 3. Append-invariance of cut-freeness below 5, for `L ≥ 8` -/

/-- The interleaved row of a word (`ev` = even-index bits, `od` = odd-index bits). -/
def a304_row {L : Nat} (w : a296_Word L) : Row :=
  ⟨(a296_evOd w.toList).1, (a296_evOd w.toList).2⟩

/-- `a296_toBlock w` is the uniform block `(r, r, r, r)`. -/
theorem a304_toBlock_eq {L : Nat} (w : a296_Word L) :
    a296_toBlock w = (a304_row w, a304_row w, a304_row w, a304_row w) := by
  rfl
#print axioms LangtonsAnt.A304.a304_toBlock_eq

/-- `a296_evOd` on an 8-element prefix is the four even/odd bits interleaved. -/
theorem a304_evOd_cons_eight (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (rest : List Bool) :
    a296_evOd (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
    (b0 :: b2 :: b4 :: b6 :: (a296_evOd rest).1, b1 :: b3 :: b5 :: b7 :: (a296_evOd rest).2) := by
  simp [a296_evOd]
#print axioms LangtonsAnt.A304.a304_evOd_cons_eight

/-- Appending a bit leaves the first 4 even-index and first 4 odd-index bits
unchanged when the list has length at least 8. -/
theorem a304_evOd_push_take4 {l : List Bool} (b : Bool) (h : 8 ≤ l.length) :
    ((a296_evOd (l ++ [b])).1).take 4 = ((a296_evOd l).1).take 4 ∧
    ((a296_evOd (l ++ [b])).2).take 4 = ((a296_evOd l).2).take 4 := by
  rcases a304_exists_cons_eight (l := l) h with ⟨b0,b1,b2,b3,b4,b5,b6,b7,rest,hshape⟩
  rw [hshape]
  simp only [List.cons_append]
  have h1 := a304_evOd_cons_eight b0 b1 b2 b3 b4 b5 b6 b7 rest
  have h2 := a304_evOd_cons_eight b0 b1 b2 b3 b4 b5 b6 b7 (rest ++ [b])
  rw [h1, h2]
  constructor <;> rfl
#print axioms LangtonsAnt.A304.a304_evOd_push_take4

/-- If two lists agree on their first 4 entries, they agree on their first `k`
entries for every `k ≤ 4`. -/
theorem a304_take_eq_of_take4 {l l' : List Bool} (h : l.take 4 = l'.take 4) (k : Nat) (hk : k ≤ 4) :
    l.take k = l'.take k := by
  have hm : min k 4 = k := Nat.min_eq_left hk
  calc
    l.take k = (l.take 4).take k := by rw [List.take_take, hm]
    _ = (l'.take 4).take k := by rw [h]
    _ = l'.take k := by rw [List.take_take, hm]
#print axioms LangtonsAnt.A304.a304_take_eq_of_take4

/-- The half-width-`k` prefix of the transported block is unchanged by appending
a bit, for `L ≥ 8` and `k ≤ 4`. -/
theorem a304_prefBlock_push {L : Nat} (w : a296_Word L) (b : Bool) (hL : 8 ≤ L) (k : Nat) (hk : k ≤ 4) :
    A243.prefBlock (a296_toBlock (w.push b)) k = A243.prefBlock (a296_toBlock w) k := by
  rw [a304_toBlock_eq (w.push b), a304_toBlock_eq w]
  unfold A243.prefBlock a304_row A234.pref
  rw [a304_toList_push]
  have hlen : w.toList.length = L := a304_toList_length w
  have h4 := a304_evOd_push_take4 (l := w.toList) b (by omega)
  have hev := a304_take_eq_of_take4 h4.1 k hk
  have hod := a304_take_eq_of_take4 h4.2 k hk
  simp [hev, hod]
#print axioms LangtonsAnt.A304.a304_prefBlock_push

/-- `a296_prefixMatchedDec k` is unchanged by appending a bit, for `L ≥ 8`, `k ≤ 4`. -/
theorem a304_prefixMatchedDec_push {L : Nat} (w : a296_Word L) (b : Bool) (hL : 8 ≤ L) (k : Nat) (hk : k ≤ 4) :
    a296_prefixMatchedDec k (w.push b) = a296_prefixMatchedDec k w := by
  unfold a296_prefixMatchedDec
  rw [a304_prefBlock_push w b hL k hk]
#print axioms LangtonsAnt.A304.a304_prefixMatchedDec_push

/-- **Append-invariance.**  `a296_cutFreeBelowDec 5` is unchanged by appending a
bit, for `L ≥ 8`: the extra bit is a free suffix that never enters the width-2 /
width-4 prefix conditions. -/
theorem a304_cutFreeBelowDec_push {L : Nat} (w : a296_Word L) (b : Bool) (hL : 8 ≤ L) :
    a296_cutFreeBelowDec 5 (w.push b) = a296_cutFreeBelowDec 5 w := by
  unfold a296_cutFreeBelowDec
  rw [show List.range 5 = [0,1,2,3,4] by rfl]
  have h1 := a304_prefixMatchedDec_push w b hL 1 (by decide)
  have h2 := a304_prefixMatchedDec_push w b hL 2 (by decide)
  have h3 := a304_prefixMatchedDec_push w b hL 3 (by decide)
  have h4 := a304_prefixMatchedDec_push w b hL 4 (by decide)
  simp [h1, h2, h3, h4]
#print axioms LangtonsAnt.A304.a304_cutFreeBelowDec_push

/-! ### 4. The bijection lands on the cut-free subset -/

/-- Cut-freeness is preserved under the extension bijection, for `L ≥ 8`:
`extend w b` is cut-free iff `w` is cut-free. -/
theorem a304_mem_cutFree_extend_iff {L : Nat} (hL : 8 ≤ L) (w : a296_Word L) (b : Bool) :
    a304_extend w b ∈ a296_cutFreeList 5 (L + 1) ↔ w ∈ a296_cutFreeList 5 L := by
  unfold a304_extend
  calc
    w.push b ∈ a296_cutFreeList 5 (L + 1)
        ↔ CutFreeBelow 5 (a296_toBlock (w.push b)) := a296_mem_cutFreeList 5 (L + 1) (w.push b)
    _ ↔ a296_cutFreeBelowDec 5 (w.push b) = true := (a296_cutFreeBelowDec_iff 5 (w.push b)).symm
    _ ↔ a296_cutFreeBelowDec 5 w = true := by rw [a304_cutFreeBelowDec_push w b hL]
    _ ↔ CutFreeBelow 5 (a296_toBlock w) := a296_cutFreeBelowDec_iff 5 w
    _ ↔ w ∈ a296_cutFreeList 5 L := (a296_mem_cutFreeList 5 L w).symm
#print axioms LangtonsAnt.A304.a304_mem_cutFree_extend_iff

/-- **Exactly two extensions.**  For `L ≥ 8`, a cut-free word `w` extends to
exactly two cut-free words of length `L+1` — the two last bits `false` and
`true` — and those two extensions are distinct. -/
theorem a304_two_extensions {L : Nat} (hL : 8 ≤ L) (w : a296_Word L)
    (hw : w ∈ a296_cutFreeList 5 L) :
    a304_extend w false ∈ a296_cutFreeList 5 (L + 1) ∧
    a304_extend w true ∈ a296_cutFreeList 5 (L + 1) ∧
    a304_extend w false ≠ a304_extend w true := by
  constructor
  · exact (a304_mem_cutFree_extend_iff hL w false).mpr hw
  · constructor
    · exact (a304_mem_cutFree_extend_iff hL w true).mpr hw
    · intro h
      change w.push false = w.push true at h
      have hb := (Vector.push_eq_push.mp h).1
      exact Bool.noConfusion hb
#print axioms LangtonsAnt.A304.a304_two_extensions

/-! ### 5. The exact decomposition and the doubling law -/

/-- **The explicit decomposition.**  For `L ≥ 8` the cut-free list at `L+1` is
EXACTLY the disjoint union of the two extensions (by `false`, by `true`) of the
cut-free list at `L`:

      a296_cutFreeList 5 (L+1)
        = (a296_cutFreeList 5 L).map (fun w => w.push false)
          ++ (a296_cutFreeList 5 L).map (fun w => w.push true).

This is the `List`-level bijection (the two maps `w ↦ w.push b` are injective
with disjoint images, and by `a304_mem_cutFree_extend_iff` their images are
exactly the two halves). -/
theorem a304_cutFreeList_succ_eq {L : Nat} (hL : 8 ≤ L) :
    a296_cutFreeList 5 (L + 1) =
      (a296_cutFreeList 5 L).map (fun w => a304_extend w false) ++
      (a296_cutFreeList 5 L).map (fun w => a304_extend w true) := by
  unfold a296_cutFreeList
  rw [show a296_allWords (L + 1) =
      (a296_allWords L).map (fun t => a304_extend t false) ++
      (a296_allWords L).map (fun t => a304_extend t true) by rfl]
  rw [List.filter_append]
  rw [List.filter_map, List.filter_map]
  have hfalse : (a296_allWords L).filter (a296_cutFreeBelowDec 5 ∘ fun t => a304_extend t false) =
      (a296_allWords L).filter (a296_cutFreeBelowDec 5) := by
    apply List.filter_congr
    intro w hw
    change a296_cutFreeBelowDec 5 (a304_extend w false) = a296_cutFreeBelowDec 5 w
    unfold a304_extend
    exact a304_cutFreeBelowDec_push w false hL
  have htrue : (a296_allWords L).filter (a296_cutFreeBelowDec 5 ∘ fun t => a304_extend t true) =
      (a296_allWords L).filter (a296_cutFreeBelowDec 5) := by
    apply List.filter_congr
    intro w hw
    change a296_cutFreeBelowDec 5 (a304_extend w true) = a296_cutFreeBelowDec 5 w
    unfold a304_extend
    exact a304_cutFreeBelowDec_push w true hL
  rw [hfalse, htrue]
#print axioms LangtonsAnt.A304.a304_cutFreeList_succ_eq

/-- **The doubling law via the bijection.**  For every `L ≥ 8`,
`|cutFreeList 5 (L+1)| = 2 · |cutFreeList 5 L|`.  A pure `List.length`
computation over the disjoint-union decomposition `a304_cutFreeList_succ_eq`. -/
theorem a304_doubling {L : Nat} (hL : 8 ≤ L) :
    (a296_cutFreeList 5 (L + 1)).length = 2 * (a296_cutFreeList 5 L).length := by
  rw [a304_cutFreeList_succ_eq hL]
  rw [List.length_append, List.length_map, List.length_map]
  omega
#print axioms LangtonsAnt.A304.a304_doubling

/-! ### 6. The closed form `43 · 2^(L-6)` (equivalently `172 · 2^(L-8)`) -/

/-- **The `172 · 2^(L-8)` plateau.**  For every `L ≥ 8`,
`|cutFreeList 5 L| = 172 · 2^(L-8)`. -/
theorem a304_cutFree_count_general (L : Nat) (hL : 8 ≤ L) :
    (a296_cutFreeList 5 L).length = 172 * 2 ^ (L - 8) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction m with
  | zero => simp [a297_cutFree_count_L8]
  | succ m ih =>
      have hge : 8 ≤ 8 + m := by omega
      rw [show 8 + (m + 1) = (8 + m) + 1 by omega]
      rw [a304_doubling hge]
      rw [ih hge]
      rw [show 8 + m + 1 - 8 = (8 + m - 8) + 1 by omega]
      rw [Nat.pow_succ]
      ac_rfl
#print axioms LangtonsAnt.A304.a304_cutFree_count_general

/-- **The `43 · 2^(L-6)` closed form.**  For every `L ≥ 8`,
`|cutFreeList 5 L| = 43 · 2^(L-6)`.  This is the commissioned closed form,
equivalent to `172 · 2^(L-8)` because `172 = 43 · 4 = 43 · 2^2`. -/
theorem a304_cutFree_count_closed (L : Nat) (hL : 8 ≤ L) :
    (a296_cutFreeList 5 L).length = 43 * 2 ^ (L - 6) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction m with
  | zero =>
      rw [a297_cutFree_count_L8]
  | succ m ih =>
      have hge : 8 ≤ 8 + m := by omega
      rw [show 8 + (m + 1) = (8 + m) + 1 by omega]
      rw [a304_doubling hge]
      rw [ih hge]
      rw [show (8 + m) + 1 - 6 = (8 + m - 6) + 1 by omega]
      rw [Nat.pow_succ]
      ac_rfl
#print axioms LangtonsAnt.A304.a304_cutFree_count_closed

/-! ### 7. `decide` cross-checks (sanity only, NOT the main proof) -/

-- **Base `L = 8` census by `decide`** over the full 256-word list, independent
-- of A297's olean (a 256-word block is measured safe; A296 measured 512 OOM).
set_option maxRecDepth 5000 in
theorem a304_sanity_L8_decide : (a296_cutFreeList 5 8).length = 172 := by
  rw [a296_cutFreeList_length_eq_countP]
  decide
#print axioms LangtonsAnt.A304.a304_sanity_L8_decide

/-- **Consistency table** `L = 8,9,10,11,12 → 172,344,688,1376,2752`, each entry
derived from the symbolic closed form (no enumeration of long words). -/
theorem a304_consistency_table :
    [8, 9, 10, 11, 12].map (fun L => (a296_cutFreeList 5 L).length) =
      [172, 344, 688, 1376, 2752] := by
  change [(a296_cutFreeList 5 8).length, (a296_cutFreeList 5 9).length,
    (a296_cutFreeList 5 10).length, (a296_cutFreeList 5 11).length,
    (a296_cutFreeList 5 12).length] = [172, 344, 688, 1376, 2752]
  rw [a304_cutFree_count_closed 8 (by decide), a304_cutFree_count_closed 9 (by decide),
    a304_cutFree_count_closed 10 (by decide), a304_cutFree_count_closed 11 (by decide),
    a304_cutFree_count_closed 12 (by decide)]
#print axioms LangtonsAnt.A304.a304_consistency_table

/-! ### 8. Explicit nonempty witnesses (zero-axiom inhabitation) -/

/-- The all-`false` length-8 word is cut-free: an explicit inhabitant of the
cut-free subset (not vacuous). -/
theorem a304_cutFree_witness_L8 :
    ∃ w : a296_Word 8, w ∈ a296_cutFreeList 5 8 := by
  refine ⟨#v[false, false, false, false, false, false, false, false], ?_⟩
  rw [a296_mem_cutFreeList]
  exact (a296_cutFreeBelowDec_iff 5 (#v[false, false, false, false, false, false, false, false])).mp (by decide)
#print axioms LangtonsAnt.A304.a304_cutFree_witness_L8

/-- `11000000` has a matched width-2 prefix, so it is NOT cut-free at `(5, 8)`:
the cut-free subset is a proper subset of all words. -/
theorem a304_nonCutFree_witness_L8 :
    ∃ w : a296_Word 8, w ∉ a296_cutFreeList 5 8 := by
  refine ⟨#v[true, true, false, false, false, false, false, false], ?_⟩
  rw [a296_mem_cutFreeList]
  intro h
  have hd : a296_cutFreeBelowDec 5 (#v[true, true, false, false, false, false, false, false]) = true :=
    (a296_cutFreeBelowDec_iff 5 (#v[true, true, false, false, false, false, false, false])).mpr h
  have hf : a296_cutFreeBelowDec 5 (#v[true, true, false, false, false, false, false, false]) = false := by decide
  rw [hf] at hd
  contradiction
#print axioms LangtonsAnt.A304.a304_nonCutFree_witness_L8

/-- An explicit cut-free inhabitant at `L = 12` (the all-`false` word), showing
the closed-form plateau is inhabited at a point beyond the base. -/
theorem a304_cutFree_witness_L12 :
    ∃ w : a296_Word 12, w ∈ a296_cutFreeList 5 12 := by
  refine ⟨#v[false, false, false, false, false, false, false, false, false, false, false, false], ?_⟩
  rw [a296_mem_cutFreeList]
  exact (a296_cutFreeBelowDec_iff 5 (#v[false, false, false, false, false, false, false, false, false, false, false, false])).mp (by decide)
#print axioms LangtonsAnt.A304.a304_cutFree_witness_L12

/-! ### 9. What this does NOT license

  * No `C < 2` counting law is claimed.  The uniform transport has exact growth
    rate 2 from `L ≥ 8`; a `C < 2` law would need a richer word→block map (the
    `a296_cutFreeCountingObligation` of A296 remains open, and for THIS uniform
    transport it is false at the rate level).
  * No trajectory or density-of-states conclusion about the ant is made; every
    statement is closed-block combinatorics over `a296_toBlock`.
  * The `43/64` plateau (`L ≥ 8`) and the doubling law are statements about the
    uniform transport only; the rich map is untouched.
  * The doubling recurrence `(L+1)` is licensed ONLY for `L ≥ 8` (the width-4
    window is fully populated); it does NOT license `7 → 8`, which is the unique
    break point (`172 ≠ 2 · 96`), nor any `L < 8` step.
  * Nothing here asserts a counting law over an arbitrary word→block transport;
    in particular the general `n`-indexed census `a296_cutFreeList n L` is not
    given a closed form (only `n = 5`).
-/

/-! ### 10. Axiom audit (one line per theorem above) -/

-- (already printed inline after each theorem)

end LangtonsAnt.A304
