import A321CutFreeRenewal

/-!
# Width-sharp anchored windows for every cutoff

The width n=5 results lift to every cutoff in the uniform transport. A first
return at width 2r really can occur after evading all previous gates, for every
r>0; the same-length witness pair differs only in the final bit. This also
explains why every newly live even gate contributes a strictly positive loss.
-/

namespace LangtonsAnt.A322

open A219 LangtonsAnt.A321

theorem height_pair_of_hit (k : Nat) (w : List Bool) (h : hit k w = true) :
    2 * cnt ((rows w).ev.take k) = k ∧ 2 * cnt ((rows w).od.take k) = k := by
  unfold hit at h
  rw [decide_eq_true_iff] at h
  simp only [MatchAt, Row.ones, Row.sgn, pref] at h
  constructor <;> omega

theorem hit_odd (j : Nat) (w : List Bool) : hit (2*j+1) w = false := by
  cases e : hit (2*j+1) w with
  | false => rfl
  | true => have h := height_pair_of_hit _ _ e; omega

/-- Largest live gate (ignoring the length restriction), in columns. -/
def gate (n : Nat) : Nat := 2*((n-1)/2)

/-- Exact number of input bits needed in the worst case. -/
def window (n : Nat) : Nat := 2 * gate n

theorem cutFree_gate (n : Nat) (w : List Bool) : cutFree n w = safe (gate n) w := by
  rw [cutFree_eq]
  by_cases h : n-1 = gate n
  · rw [h]
  · have e : n-1 = gate n + 1 := by unfold gate at *; omega
    rw [e, safe, gate, hit_odd]
    simp

theorem take_gate (m : Nat) (w : List Bool) : safe m (w.take (2*m)) = safe m w := by
  by_cases h : w.length ≤ 2*m
  · rw [List.take_of_length_le h]
  · have e := safe_append m m (w.take (2*m)) (w.drop (2*m))
      (List.length_take_of_le (by omega)) (by omega)
    rw [List.take_append_drop] at e
    exact e.symm

theorem cutFree_take (n : Nat) (w : List Bool) :
    cutFree n w = safe (gate n) (w.take (window n)) := by
  rw [cutFree_gate, window, take_gate]

theorem pairs_replicate (r : Nat) (b : Bool) :
    (rows (List.replicate (2*r) b)).ev = List.replicate r b ∧
    (rows (List.replicate (2*r) b)).od = List.replicate r b := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega]
    simp only [List.replicate_succ, rows, ih, and_self]

theorem cnt_const (j : Nat) (b : Bool) :
    cnt (List.replicate j b) = if b then j else 0 := by
  induction j with
  | zero => simp [cnt]
  | succ j ih => cases b <;> simp [List.replicate_succ, cnt, ih] <;> omega

/-- Two synchronous walks. Both stay strictly positive at every nonempty
prefix through column 2r+1; both end at height 1. -/
def stem (r : Nat) : List Bool :=
  List.replicate (2*(r+1)) true ++ List.replicate (2*r) false

theorem stem_length (r : Nat) : (stem r).length = 2*(2*r+1) := by
  simp only [stem, List.length_append, List.length_replicate]
  omega

theorem stem_rows (r : Nat) :
    (rows (stem r)).ev = List.replicate (r+1) true ++ List.replicate r false ∧
    (rows (stem r)).od = List.replicate (r+1) true ++ List.replicate r false := by
  have h := rows_append (r+1) (List.replicate (2*(r+1)) true) (List.replicate (2*r) false)
    List.length_replicate
  unfold stem
  simp only [h, pairs_replicate, and_self]

theorem no_early_hit (r k : Nat) (hk : 0 < k) (hle : k ≤ 2*r+1) :
    hit k (stem r) = false := by
  cases e : hit k (stem r) with
  | false => rfl
  | true =>
    have h := (height_pair_of_hit _ _ e).1
    rw [(stem_rows r).1, List.take_append, List.take_replicate, List.take_replicate,
        cnt_append, cnt_const, cnt_const] at h
    simp at h
    omega

theorem stem_safe (r k : Nat) (h : k ≤ 2*r+1) : safe k (stem r) = true := by
  induction k with
  | zero => rfl
  | succ k ih => rw [safe, ih (by omega), no_early_hit _ _ (by omega) h]; rfl

/-- false closes both walks, true leaves the odd walk at height 2. -/
def witness (r : Nat) (b : Bool) : List Bool := stem r ++ [false, b]

theorem witness_length (r : Nat) (b : Bool) : (witness r b).length = 2*(2*r+2) := by
  simp only [witness, stem_length, List.length_append, List.length_cons, List.length_nil]
  omega

theorem witness_last (r : Nat) (b : Bool) : hit (2*r+2) (witness r b) = !b := by
  rw [hit_exact _ _ (witness_length _ _)]
  have h := rows_append (2*r+1) (stem r) [false, b] (stem_length r)
  unfold witness atPair height
  rw [h.1, h.2, (stem_rows r).1, (stem_rows r).2]
  cases b <;> simp [rows, cnt_append, cnt_const, cnt] <;> omega

theorem witness_early (r : Nat) (b : Bool) : safe (2*r+1) (witness r b) = true := by
  unfold witness
  rw [safe_append _ _ _ _ (stem_length r) (by omega), stem_safe _ _ (by omega)]

theorem witness_decision (r : Nat) (b : Bool) : safe (2*r+2) (witness r b) = b := by
  rw [safe, witness_early, witness_last]
  simp

theorem witness_prefix (r d : Nat) (h : d < 2*(2*r+2)) :
    (witness r false).take d = (witness r true).take d := by
  have hp : d ≤ (stem r ++ [false]).length := by
    simp only [List.length_append, stem_length, List.length_cons, List.length_nil]
    omega
  have e (b : Bool) : witness r b = (stem r ++ [false]) ++ [b] := by
    simp [witness]
  rw [e false, e true] -- normalize both witnesses
  rw [List.take_append_of_le_length hp, List.take_append_of_le_length hp]

/-- The cutoff needs exactly 4*floor((n−1)/2) bits in the worst case.
Necessity holds even when comparing only words of the same length. -/
theorem window_sharp (n d : Nat) :
    (∀ u v : List Bool, u.length = v.length → u.take d = v.take d →
      cutFree n u = cutFree n v) ↔ window n ≤ d := by
  constructor
  · intro hs
    by_cases h : window n ≤ d
    · exact h
    · have hpos : (n-1)/2 > 0 := by unfold window gate at h; omega
      let r := (n-1)/2 - 1
      have hg : gate n = 2*r+2 := by unfold gate r; omega
      have he := hs (witness r false) (witness r true)
        (by rw [witness_length, witness_length]) (witness_prefix r d (by unfold window at h; omega))
      rw [cutFree_gate, cutFree_gate, hg, witness_decision, witness_decision] at he
      contradiction
  · intro h u v _ hp
    have e := congrArg (List.take (window n)) hp
    rw [List.take_take, List.take_take, Nat.min_eq_left h] at e
    rw [cutFree_take, cutFree_take, e]

theorem free_tail (m t : Nat) : free m (2*m+t) = free m (2*m) * 2^t := by
  unfold free census
  rw [show 2^t = mass t (fun _ => 1) by rw [mass_const, Nat.mul_one]]
  apply mass_product
  intro x y hx _
  rw [safe_append m m x y hx (by omega), Nat.mul_one]

theorem cutFreeList_gate (n L : Nat) : (cutFreeList n L).length = free (gate n) L := by
  unfold cutFreeList free census
  rw [words_mass]
  simp only [cutFree_gate, Bool.and_true]

/-- Uniform closed form with its exact family-relative (not spatial) window. -/
theorem plateau (n L : Nat) (h : window n ≤ L) :
    (cutFreeList n L).length = freeCount (gate n) (window n) * 2^(L-window n) := by
  rw [cutFreeList_gate]
  have e := free_tail (gate n) (L-window n)
  change free _ (window n + (L-window n)) = free _ (window n) * _ at e
  rw [Nat.add_sub_of_le h, free_eq (gate n) (window n)] at e
  exact e

theorem cutFree10_plateau (L : Nat) (h : 16 ≤ L) :
    (cutFreeList 10 L).length = 39340 * 2^(L-16) := by
  have e : freeCount (gate 10) (window 10) = 39340 := by decide +kernel
  rw [plateau 10 L h, e]
  rfl

theorem mass_ge_word (L : Nat) (f : List Bool → Nat) (w : List Bool) (h : w.length = L) :
    f w ≤ mass L f := by
  subst L
  induction w generalizing f with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    rw [List.length_cons, mass]
    cases b with
    | false => exact Nat.le_trans (ih (fun x => f (false :: x))) (Nat.le_add_right _ _)
    | true => exact Nat.le_trans (ih (fun x => f (true :: x))) (Nat.le_add_left _ _)

/-- Every positive even-width gate contributes a genuinely new forbidden prefix. -/
theorem first_even_pos (r : Nat) : 0 < first (2*r+1) := by
  unfold first bridges census
  apply Nat.lt_of_lt_of_le _ (mass_ge_word _ _ (witness r false) (witness_length r false))
  rw [witness_early, ← hit_exact _ _ (witness_length r false), witness_last]
  decide

theorem first_odd_zero (r : Nat) : first (2*r) = 0 := by
  unfold first bridges census
  have h : mass (2*(2*r+1)) (fun _ => 0) = 0 := by rw [mass_const, Nat.mul_zero]
  refine Eq.trans ?_ h
  apply mass_congr
  intro x hx
  rw [← hit_exact _ _ hx, hit_odd]
  simp [bit]

theorem free_odd (r L : Nat) : free (2*r+1) L = free (2*r) L := by
  unfold free census
  apply mass_congr
  intro x _
  rw [safe, hit_odd]
  simp

/-- All positive even gates are strict exactly when the word is long enough. -/
theorem strict_iff (n L : Nat) :
    (cutFreeList (n+1) L).length < (cutFreeList n L).length ↔
      0 < n ∧ n % 2 = 0 ∧ 2*n ≤ L := by
  rw [cutFreeList_eq_free, cutFreeList_eq_free]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    by_cases he : (m+1)%2 = 0
    · by_cases hl : 2*(m+1) ≤ L
      · have hm : m = 2*(m/2)+1 := by omega
        have hf : 0 < first m := by
          rw [hm]
          exact first_even_pos _
        have hmul : 0 < first m * 2^(L-2*(m+1)) := Nat.mul_pos hf (Nat.pow_pos (by decide))
        have hr := free_renewal m L hl
        exact iff_of_true (by omega) ⟨by omega, he, hl⟩
      · rw [free_short m L (by omega)]
        simp [hl]
    · have hodd : free (m+1) L = free m L := by
        have hm : m = 2*(m/2) := by omega
        rw [hm, free_odd]
      rw [hodd]
      simp [he]

/-- Sharp collapse and exact first-hit deficit for the round-41 width jump. -/
theorem deficit_10_vs_8 (L : Nat) :
    (cutFreeList 8 L).length =
      (cutFreeList 10 L).length + if 16 ≤ L then 1876 * 2^(L-16) else 0 := by
  rw [cutFreeList_eq_free, cutFreeList_gate]
  change free 7 L = free 8 L + _
  split
  · rename_i h
    have e := free_renewal 7 L h
    rw [first_eight] at e
    exact e
  · rename_i h
    rw [free_short 7 L (by omega), Nat.add_zero]

theorem collapse_10_vs_8_iff (L : Nat) :
    (cutFreeList 8 L).length = (cutFreeList 10 L).length ↔ L ≤ 15 := by
  rw [deficit_10_vs_8]
  split
  · have hp : 0 < 1876 * 2^(L-16) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

#print axioms height_pair_of_hit
#print axioms hit_odd
#print axioms cutFree_gate
#print axioms take_gate
#print axioms cutFree_take
#print axioms pairs_replicate
#print axioms cnt_const
#print axioms stem_length
#print axioms stem_rows
#print axioms no_early_hit
#print axioms stem_safe
#print axioms witness_length
#print axioms witness_last
#print axioms witness_early
#print axioms witness_decision
#print axioms witness_prefix
#print axioms window_sharp
#print axioms free_tail
#print axioms cutFreeList_gate
#print axioms plateau
#print axioms cutFree10_plateau
#print axioms mass_ge_word
#print axioms first_even_pos
#print axioms first_odd_zero
#print axioms free_odd
#print axioms strict_iff
#print axioms deficit_10_vs_8
#print axioms collapse_10_vs_8_iff

end LangtonsAnt.A322
