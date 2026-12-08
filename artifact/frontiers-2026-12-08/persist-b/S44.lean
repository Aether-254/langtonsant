import S43

/-!
# S44 — Round 124 (track B): the pointwise rank law `(N_i)` is a pure `x`-order law

Round 123 (§125.5 of `research/persist-B-diagonal-m3-2026-11-22.md`) refuted the
`(N)`-only route to `c <= b`: a genuine single closed walk with drift `(2,-2)`,
span `6`, `P = 68` satisfies the *class-level* turn counts `(N)`
(`PeriodicGrowthResidue.ConsistentWord.class_turn_counts`) but has `b = 1 < 2 = c`.
The discriminating condition is the **pointwise** law

    (N_i)    w i = (Drift.stableRank P w i % 2 = 1)

which is also a kernel theorem (`Drift.consistentWord_stableRank_color`).

This file proves the structural bridge that makes `(N_i)` *geometric*.  For the
two-cell diagonal drift `v = (2,-2)`:

* `wordPos_fst_parity` — the `x`-coordinate is a clock: `x_i ≡ (i+1)/2 (mod 2)`.
  (Reproved here: the repo's copy is `private`.)
* `laneClock` — the lane `x_i mod 2` depends on the phase index alone.
* `sameClass_two_iff_layer_clock` — **the translation class of a phase is
  determined by `(layer, clock)`**, i.e. by the cell `(L_i, i mod 4)`.  No
  consistency hypothesis is needed: this is pure geometry of `(2,-2)`.
* `stableTime_lt_iff_fst` — inside a class, the `stableTime` order is exactly the
  **`x`-descending** order (ties broken by the phase index).
* `stableRank_eq_count_fst` — hence `stableRank_i` is a *count of larger `x`*:
  `rank_i = #{j : same class, x_j > x_i or (x_j = x_i and j < i)}`.
* `color_iff_count_fst` — the pointwise law in that purely geometric form.
* `stableRank_zero_fst_ge` — a rank-zero phase is the maximum-`x` phase of its
  class ("first visit is white").
* `filter_or_single_length`, `filter_sublist_of_imp`, `filter_len_lt_of_imp` —
  core-only list counting lemmas (no Mathlib in this repository).
* `filter_len_of_rank_step`, `sameCell_next_color_flip` — **the cell law**: two
  *consecutive* visits to the same grid cell read opposite colours.  This is
  exactly the property that the Round 123 counterexamples violate (CEX2 reads
  white three times at one cell), and it is *cell-local*: it is the semi-local
  obstruction which `(N)` throws away and `(N_i)` keeps.

Everything is checked by the Lean kernel only (no `sorry`, no `axiom`, no
`native_decide`); axiom audits are at the end of the file.
-/

namespace LangtonsAnt
namespace S44

open DiagonalMultipleLanes

/-! ## 0. Two elementary bridges to the `(2,-2)` class relation -/

/-- `(2,-2)`-class membership, in the coordinates the lane cylinder uses. -/
theorem sameClass_two_iff (p q : Point) :
    Drift.SameClass (2, -2) p q ↔ layer p = layer q ∧ p.1 % 2 = q.1 % 2 := by
  have h := DiagonalMultipleLanes.sameClass_diagDrift_iff (m := 2) (by decide) p q
  rw [show diagDrift 2 = (((2 : Int), (-2 : Int))) from rfl] at h
  exact h

/-- Two grid points with the same layer and the same `x` are equal. -/
theorem point_eq_of_layer_fst {p q : Point} (hl : layer p = layer q) (hx : p.1 = q.1) :
    p = q := by
  have h1 : p.1 + p.2 = q.1 + q.2 := by simpa [layer, weight] using hl
  have h2 : p.2 = q.2 := by omega
  exact Prod.ext hx h2

/-! ## 1. The `x`-clock: `x_i ≡ (i+1)/2 (mod 2)` -/

/-- The `x`-coordinate of phase `n` advances by `±1` exactly on the horizontal
steps, i.e. exactly on the odd-indexed steps; hence its parity is the clock
`(n+1)/2`.  (Same proof as the `private` `wordPos_fst_parity` of
`TwoCellDiagonalExtremal`, reproved here because that one is not exported.) -/
theorem wordPos_fst_parity (w : Nat → Bool) (n : Nat) :
    ((wordPos w n).1 - (((n + 1) / 2 : Nat) : Int)) % 2 = 0 := by
  induction n with
  | zero => simp [wordPos, wordTrace]
  | succ n ih =>
    have hax := wordTrace_axis w n
    have hpos : wordPos w (n + 1) = move (wordPos w n) (turn (w n) (wordTrace w n).2) := rfl
    rw [hpos]
    cases hd' : (wordTrace w n).2 <;> rw [hd'] at hax <;> cases w n <;>
      simp only [Direction.horizontal, turn, Direction.left, Direction.right, move,
        Bool.false_eq_true, ite_true, ite_false] at hax ⊢
    all_goals
      try (have hodd : n % 2 = 1 := of_decide_eq_true hax.symm; omega)
      try (have hev : ¬ (n % 2 = 1) := by
            intro ho; rw [ho] at hax; simp at hax
           omega)

/-- **The lane clock.**  For drift `(2,-2)` the lane `x_i mod 2` is a function of
the phase index alone. -/
theorem laneClock (w : Nat → Bool) (i : Nat) :
    (wordPos w i).1 % 2 = ((((i + 1) / 2 : Nat)) : Int) % 2 := by
  have h := wordPos_fst_parity w i
  omega

/-! ## 2. The translation class of a phase is `(layer, clock)` -/

/-- **A `(2,-2)` translation class is determined by `(layer, x mod 2)`**, and with
`laneClock` the lane is the *clock* `(i+1)/2 mod 2`.  Hence the classes are the
cells `(L_i, clock_i)`: for each layer there are exactly two of them, and the
phase index decides which. -/
theorem sameClass_two_iff_layer_clock (w : Nat → Bool) (i j : Nat) :
    Drift.SameClass (2, -2) (wordPos w i) (wordPos w j) ↔
      layer (wordPos w i) = layer (wordPos w j) ∧
        ((((i + 1) / 2 : Nat)) : Int) % 2 = ((((j + 1) / 2 : Nat)) : Int) % 2 := by
  rw [sameClass_two_iff]
  constructor
  · rintro ⟨hl, hmod⟩
    refine ⟨hl, ?_⟩
    have hi := laneClock w i
    have hj := laneClock w j
    omega
  · rintro ⟨hl, hclock⟩
    refine ⟨hl, ?_⟩
    have hi := laneClock w i
    have hj := laneClock w j
    omega

/-! ## 3. Inside a class the `stableTime` order is the `x`-descending order -/

/-- Integer decomposition of a coordinate by `2` (core only, no Mathlib). -/
theorem fst_eq_two_mul_ediv_add_emod (p : Point) :
    p.1 = 2 * (p.1 / 2) + p.1 % 2 := by
  have h := Int.mul_ediv_add_emod p.1 2
  omega

/-- **Key order lemma.**  Two phases of the same `(2,-2)`-class: the one with the
larger `x` has the smaller `stableTime`; equal `x` is broken by the phase index.
So the class order used by `stableRank` is literally "scan the class from large
`x` to small `x`". -/
theorem stableTime_lt_iff_fst {P : Nat} {w : Nat → Bool}
    {i j : Nat} (hi : i < P) (hj : j < P)
    (hsc : Drift.SameClass (2, -2) (wordPos w i) (wordPos w j)) :
    Drift.stableTime (2, -2) P w i < Drift.stableTime (2, -2) P w j ↔
      (wordPos w i).1 > (wordPos w j).1 ∨
        ((wordPos w i).1 = (wordPos w j).1 ∧ i < j) := by
  have hpar : (wordPos w i).1 % 2 = (wordPos w j).1 % 2 :=
    (sameClass_two_iff _ _).mp hsc |>.2
  have hdi : 2 * ((wordPos w i).1 / 2) + (wordPos w i).1 % 2 = (wordPos w i).1 :=
    Int.mul_ediv_add_emod _ 2
  have hdj : 2 * ((wordPos w j).1 / 2) + (wordPos w j).1 % 2 = (wordPos w j).1 :=
    Int.mul_ediv_add_emod _ 2
  have hsi : Drift.stableTime (2, -2) P w i =
      (i : Int) - (P : Int) * ((wordPos w i).1 / 2) := by
    simp [Drift.stableTime, Drift.lift]
  have hsj : Drift.stableTime (2, -2) P w j =
      (j : Int) - (P : Int) * ((wordPos w j).1 / 2) := by
    simp [Drift.stableTime, Drift.lift]
  have hP0 : (0 : Int) ≤ (P : Int) := by exact_mod_cast Nat.zero_le P
  have hiP : (i : Int) < (P : Int) := by exact_mod_cast hi
  have hj0 : (0 : Int) ≤ (j : Int) := by exact_mod_cast Nat.zero_le j
  -- the monotone bound: a larger `x` forces a larger lift by at least one period
  have hub : (wordPos w i).1 > (wordPos w j).1 →
      (P : Int) ≤ (P : Int) * ((wordPos w i).1 / 2) - (P : Int) * ((wordPos w j).1 / 2) := by
    intro hgt
    have h2 : (P : Int) * 1 ≤ (P : Int) * ((wordPos w i).1 / 2 - (wordPos w j).1 / 2) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hP0
    rw [Int.mul_sub, Int.mul_one] at h2
    exact h2
  have hlb : (wordPos w i).1 < (wordPos w j).1 →
      (P : Int) ≤ (P : Int) * ((wordPos w j).1 / 2) - (P : Int) * ((wordPos w i).1 / 2) := by
    intro hlt
    have h2 : (P : Int) * 1 ≤ (P : Int) * ((wordPos w j).1 / 2 - (wordPos w i).1 / 2) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hP0
    rw [Int.mul_sub, Int.mul_one] at h2
    exact h2
  constructor
  · intro hlt
    rw [hsi, hsj] at hlt
    by_cases hlt' : (wordPos w i).1 < (wordPos w j).1
    · exfalso
      have hbig := hlb hlt'
      omega
    · by_cases heq : (wordPos w i).1 = (wordPos w j).1
      · refine Or.inr ⟨heq, ?_⟩
        have hli : (wordPos w i).1 / 2 = (wordPos w j).1 / 2 := by rw [heq]
        rw [hli] at hlt
        omega
      · exact Or.inl (by omega)
  · rintro (h | ⟨h, hij⟩)
    · rw [hsi, hsj]
      have hbig := hub h
      omega
    · rw [hsi, hsj, h]
      have : (i : Int) < (j : Int) := by exact_mod_cast hij
      omega

/-! ## 4. The `x`-order counting predicate, and `stableRank` as its count -/

/-- `j` counts as an *earlier* visit of `i`'s cell in the class `x`-order. -/
def earlierFst (w : Nat → Bool) (i j : Nat) : Bool :=
  decide ((wordPos w j).1 > (wordPos w i).1 ∨
    ((wordPos w j).1 = (wordPos w i).1 ∧ j < i))

theorem earlierFst_true_iff {w : Nat → Bool} {i j : Nat} :
    earlierFst w i j = true ↔
      ((wordPos w j).1 > (wordPos w i).1 ∨
        ((wordPos w j).1 = (wordPos w i).1 ∧ j < i)) := by
  unfold earlierFst
  rw [decide_eq_true_eq]

theorem earlierFst_self (w : Nat → Bool) (i : Nat) : earlierFst w i i = false := by
  unfold earlierFst
  simp

/-- **The pointwise rank law is a pure `x`-order count.**  Within its class, a
phase's `stableRank` is the number of class phases with strictly larger `x`,
ties broken by the phase index (a phase counts an earlier index at the same `x`). -/
theorem stableRank_eq_count_fst {P : Nat} {w : Nat → Bool}
    (hd : wordDrift P w = (2, -2)) {i : Nat} (hi : i < P) :
    Drift.stableRank P w i =
      ((Drift.classPhases (2, -2) P w (wordPos w i)).filter (earlierFst w i)).length := by
  have hv : ((2 : Int), (-2 : Int)) ≠ (0, 0) := by decide
  rw [Drift.stableRank_eq_count_lt (v := (2, -2)) (c := wordPos w i)
    hd hv (Drift.mem_classPhases.mpr ⟨hi, Drift.SameClass.refl _ _⟩)]
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  have hjP : j < P := (Drift.mem_classPhases.mp hj).1
  have hsc : Drift.SameClass (2, -2) (wordPos w j) (wordPos w i) :=
    (Drift.mem_classPhases.mp hj).2
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, earlierFst_true_iff]
  exact stableTime_lt_iff_fst hjP hi hsc

/-- **The pointwise law in `x`-form** (`(N_i)` without `stableTime`). -/
theorem color_iff_count_fst {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2)) {i : Nat} (hi : i < P) :
    w i = true ↔
      ((Drift.classPhases (2, -2) P w (wordPos w i)).filter (earlierFst w i)).length % 2 = 1 := by
  rw [Drift.consistentWord_stableRank_color h hi, stableRank_eq_count_fst hd hi,
    decide_eq_true_eq]

/-- **First visit is white.**  A rank-zero phase is the maximum-`x` phase of its
class. -/
theorem stableRank_zero_fst_ge {P : Nat} {w : Nat → Bool}
    (hd : wordDrift P w = (2, -2)) {i j : Nat} (hi : i < P) (hj : j < P)
    (hsc : Drift.SameClass (2, -2) (wordPos w j) (wordPos w i))
    (hr : Drift.stableRank P w i = 0) :
    (wordPos w j).1 ≤ (wordPos w i).1 := by
  have hcount := stableRank_eq_count_fst hd hi
  rw [hr] at hcount
  have hnil : (Drift.classPhases (2, -2) P w (wordPos w i)).filter (earlierFst w i) = [] :=
    List.length_eq_zero_iff.mp hcount.symm
  have hjC : j ∈ Drift.classPhases (2, -2) P w (wordPos w i) :=
    Drift.mem_classPhases.mpr ⟨hj, hsc⟩
  by_cases hgt : (wordPos w j).1 > (wordPos w i).1
  · exfalso
    have hmem : j ∈ (Drift.classPhases (2, -2) P w (wordPos w i)).filter (earlierFst w i) := by
      rw [List.mem_filter]
      exact ⟨hjC, by rw [earlierFst_true_iff]; exact Or.inl hgt⟩
    rw [hnil] at hmem
    simp at hmem
  · omega

/-! ## 5. Core-only list counting lemmas -/

/-- Appending one extra element `a` (with `p a = false`) to a filter increases
the count by exactly one. -/
theorem filter_or_single_length {α : Type} [DecidableEq α] {l : List α}
    {p : α → Bool} {a : α} (_hnd : l.Nodup) (ha : a ∈ l) (hpa : p a = false) :
    (l.filter (fun x => p x || decide (x = a))).length = (l.filter p).length + 1 := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hxnot, hndxs⟩ := List.nodup_cons.mp _hnd
    rw [List.filter_cons, List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      have hpx : p x = false := hpa
      have hcongr : xs.filter (fun y => p y || decide (y = x)) = xs.filter p := by
        apply List.filter_congr
        intro y hy
        have hyne : y ≠ x := fun he => hxnot (he ▸ hy)
        simp [hyne]
      rw [hcongr, hpx]
      simp
    · have hmem : a ∈ xs := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hxa
        · exact h
      have hpred : (p x || decide (x = a)) = p x := by
        rw [decide_eq_false_iff_not.mpr hxa]
        simp
      rw [hpred]
      by_cases hpx : p x = true
      · have hgoal : (x :: List.filter (fun x => p x || decide (x = a)) xs).length
            = (x :: List.filter p xs).length + 1 := by
          simp only [List.length_cons]
          have := ih hndxs hmem
          omega
        simpa [hpx] using hgoal
      · simpa [hpx] using ih hndxs hmem

/-- Filtering is monotone in the predicate (as a sublist). -/
theorem filter_sublist_of_imp {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    have hx : p x = true → q x = true := h x (by simp)
    have hxs : ∀ y ∈ xs, p y = true → q y = true :=
      fun y hy => h y (by simp [hy])
    have ih' := ih hxs
    by_cases hpx : p x = true
    · have hqx : q x = true := hx hpx
      rw [ite_eq_left hpx, ite_eq_left hqx]
      exact ih'.cons_cons x
    · by_cases hqx : q x = true
      · rw [ite_eq_right hpx, ite_eq_left hqx]
        exact ih'.cons x
      · rw [ite_eq_right hpx, ite_eq_right hqx]
        exact ih'

/-- Strict version: a monotone predicate which is true for one element where the
other is false strictly increases the filter length. -/
theorem filter_len_lt_of_imp {α : Type} {l : List α} {p q : α → Bool} {a : α}
    (_hnd : l.Nodup) (ha : a ∈ l) (hqa : q a = true) (hpa : p a = false)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length < (l.filter q).length := by
  have hs := filter_sublist_of_imp (l := l) (p := p) (q := q) h
  have hle := hs.length_le
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hEq : l.filter p = l.filter q := hs.eq_of_length heq
    have hmemq : a ∈ l.filter q := by
      rw [List.mem_filter]
      exact ⟨ha, hqa⟩
    rw [← hEq] at hmemq
    have hpa' : p a = true := (List.mem_filter.mp hmemq).2
    rw [hpa] at hpa'
    simp at hpa'

/-! ## 6. The cell law: consecutive visits to one cell flip colour -/

/-- **Rank step at the same cell.**  If `j` is the *next* visit to the cell read at
phase `i`, then `stableRank` increases by exactly one: no class phase sits strictly
between the two unrolled times, because the only class phases at that `x` level
with an intermediate index would be another visit of the same cell. -/
theorem filter_len_of_rank_step {P : Nat} {w : Nat → Bool}
    (hd : wordDrift P w = (2, -2)) {i j : Nat} (hi : i < P) (hj : j < P) (hij : i < j)
    (hsame : wordPos w i = wordPos w j)
    (hnone : ∀ k, i < k → k < j → wordPos w k ≠ wordPos w i)
    (hsc : Drift.SameClass (2, -2) (wordPos w j) (wordPos w i)) :
    Drift.stableRank P w j = Drift.stableRank P w i + 1 := by
  have hsc' : Drift.SameClass (2, -2) (wordPos w i) (wordPos w j) := hsc.symm
  have hCi : Drift.classPhases (2, -2) P w (wordPos w i)
      = Drift.classPhases (2, -2) P w (wordPos w j) :=
    Drift.classPhases_congr P w hsc'
  have hcount_i := stableRank_eq_count_fst hd hi
  have hcount_j := stableRank_eq_count_fst hd hj
  rw [hCi] at hcount_i
  rw [hcount_i, hcount_j]
  have hlay : ∀ k ∈ Drift.classPhases (2, -2) P w (wordPos w j),
      layer (wordPos w k) = layer (wordPos w i) := by
    intro k hk
    have hkC : Drift.SameClass (2, -2) (wordPos w k) (wordPos w j) :=
      (Drift.mem_classPhases.mp hk).2
    have h1 : layer (wordPos w k) = layer (wordPos w j) := (sameClass_two_iff _ _).mp hkC |>.1
    have h2 : layer (wordPos w j) = layer (wordPos w i) := (sameClass_two_iff _ _).mp hsc |>.1
    rw [h1, h2]
  have hpt : ∀ k ∈ Drift.classPhases (2, -2) P w (wordPos w j),
      earlierFst w j k = (earlierFst w i k || decide (k = i)) := by
    intro k hk
    have hxij : (wordPos w j).1 = (wordPos w i).1 := by rw [hsame]
    apply Bool.eq_iff_iff.mpr
    rw [earlierFst_true_iff, Bool.or_eq_true, earlierFst_true_iff, decide_eq_true_eq]
    constructor
    · rintro (hgt | ⟨heq, hlt⟩)
      · exact Or.inl (Or.inl (by omega))
      · by_cases hki : k = i
        · exact Or.inr hki
        · refine Or.inl (Or.inr ⟨by omega, ?_⟩)
          rcases Nat.lt_or_gt_of_ne hki with h' | h'
          · exact h'
          · exfalso
            have hcell : wordPos w k = wordPos w i :=
              point_eq_of_layer_fst (hlay k hk) (by omega)
            exact hnone k h' hlt hcell
    · rintro (hgt | hki)
      · rcases hgt with hgt | ⟨heq, hlt⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩
      · subst hki
        exact Or.inr ⟨by rw [hsame], hij⟩
  have hfilter : (Drift.classPhases (2, -2) P w (wordPos w j)).filter (earlierFst w j)
      = (Drift.classPhases (2, -2) P w (wordPos w j)).filter
          (fun k => earlierFst w i k || decide (k = i)) :=
    List.filter_congr hpt
  rw [hfilter]
  exact filter_or_single_length (Drift.classPhases_nodup _ _ _ _)
    (Drift.mem_classPhases.mpr ⟨hi, hsc'⟩) (earlierFst_self w i)

/-- **The cell law (the `(N_i)` obstruction).**  If `j` is the *next* visit to the
cell visited at phase `i`, then the ant reads the opposite colour at `j`: the cell
has been flipped once in between.  This is exactly what the Round 123 `(N)`-models
violate (CEX2 reads white three times at one cell). -/
theorem sameCell_next_color_flip {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2))
    {i j : Nat} (hi : i < P) (hj : j < P) (hij : i < j)
    (hsame : wordPos w i = wordPos w j)
    (hnone : ∀ k, i < k → k < j → wordPos w k ≠ wordPos w i) :
    w i ≠ w j := by
  have hsc : Drift.SameClass (2, -2) (wordPos w j) (wordPos w i) := by
    rw [hsame]; exact Drift.SameClass.refl _ _
  have hstep := filter_len_of_rank_step hd hi hj hij hsame hnone hsc
  have hci := Drift.consistentWord_stableRank_color h hi
  have hcj := Drift.consistentWord_stableRank_color h hj
  have hmod := Nat.mod_lt (Drift.stableRank P w i) (by decide : 0 < 2)
  rw [hci, hcj, hstep]
  by_cases hk : Drift.stableRank P w i % 2 = 1
  · have hk' : ¬ (Drift.stableRank P w i + 1) % 2 = 1 := by omega
    simp [hk, hk']
  · have hk2 : (Drift.stableRank P w i + 1) % 2 = 1 := by omega
    simp [hk, hk2]

end S44
end LangtonsAnt

#print axioms LangtonsAnt.S44.sameClass_two_iff
#print axioms LangtonsAnt.S44.point_eq_of_layer_fst
#print axioms LangtonsAnt.S44.wordPos_fst_parity
#print axioms LangtonsAnt.S44.laneClock
#print axioms LangtonsAnt.S44.sameClass_two_iff_layer_clock
#print axioms LangtonsAnt.S44.fst_eq_two_mul_ediv_add_emod
#print axioms LangtonsAnt.S44.stableTime_lt_iff_fst
#print axioms LangtonsAnt.S44.earlierFst_self
#print axioms LangtonsAnt.S44.stableRank_eq_count_fst
#print axioms LangtonsAnt.S44.color_iff_count_fst
#print axioms LangtonsAnt.S44.stableRank_zero_fst_ge
#print axioms LangtonsAnt.S44.filter_or_single_length
#print axioms LangtonsAnt.S44.filter_sublist_of_imp
#print axioms LangtonsAnt.S44.filter_len_lt_of_imp
#print axioms LangtonsAnt.S44.filter_len_of_rank_step
#print axioms LangtonsAnt.S44.sameCell_next_color_flip
