/-
  Front B′ / Round 148 (P5 lane, round-34).  **Exact fiber cardinalities of the
  retired port quantity `bp143_Q`: the popcount fiber is the binomial coefficient,
  so the voltage fiber `Q = N − 2p` has the same binomial cardinality, vanishes off
  the parity class of `N`, and the extremes are singletons.**

  ## Where this sits in the campaign

  Front B′ is RETIRED.  BP144 proved `bp143_Q w N = N − 2·popcount w N`
  (`bp144_Q_eq_popcount`), i.e. `bp143_Q` is a linear re-encoding of the prefix
  popcount.  This file does the exact *counting*: for finite horizon `N`, the
  number of length-`N` binary words with exactly `p` black reads is the binomial
  coefficient, and — because `Q = N − 2p` is an injective map `p ↦ N − 2p` — the
  voltage fiber `{Q = N − 2p}` has the same cardinality, the voltage fiber of any
  `q` of the wrong parity is empty, and the two extreme fibers `{Q = N}` and
  `{Q = −N}` are singletons.  This only **strengthens the retirement**: it pins
  down, exactly, the finite-`N` fiber sizes of the re-encoding; it does not revive
  B′.

  ## What this file proves (all in the kernel)

  Since this checkout has **no `Nat.choose`** and no Mathlib, `bp148_binomial` is
  the Pascal-recurrence binomial, and the count is taken over the canonical
  length-`N` binary enumeration `bp148_words`.

  1. `bp148_extend_popcount` — `bp144_popcount (bp148_extend l) l.length =
     bp148_countTrue l`: the prefix popcount of the canonical infinite-word
     extension of a finite list equals the list's `true`-count.  (Bridge between
     the accepted BP144 popcount and the finite-list census.)
  2. `bp148_fiberCount_eq_binomial` — `bp148_fiberCount N p = bp148_binomial N p`
     for **every** `N p` (no `p ≤ N` hypothesis needed; the binomial is `0` when
     `p > N`).  Proved by induction on `N` through the first-bit Pascal recurrence
     `bp148_fiberCount_succ` of `bp148_words` — the standard first-bit argument —
     **not** by `decide` on small numerals.
  3. `bp148_voltageFiber_eq_binomial` — `bp148_voltageFiber N (N − 2p) =
     bp148_binomial N p` (for `p ≤ N`): the voltage fiber of `q = N − 2p` is the
     binomial fiber.  From `bp148_Q_eq_p_iff` (`Q = N − 2p ⟺ popcount = p` for
     length-`N` words), which uses `bp144_Q_eq_popcount` + the bridge (1).
  4. `bp148_voltageFiber_parity_zero` — if `q ≢ N (mod 2)` then
     `bp148_voltageFiber N q = 0`: the wrong-parity voltage fiber is empty.
  5. Extremal corollaries, all derived from (3):
     `bp148_voltageFiber_N : voltageFiber N N = 1`,
     `bp148_voltageFiber_negN : voltageFiber N (−N) = 1`,
     `bp148_voltageFiber_zero_even : voltageFiber N 0 = bp148_binomial N (N/2)`
     (for even `N`).
     `bp148_Q_extremal_iff` re-derives BP146's extremal iff on this file's own
     proof tree (`Q = N ⟺ popcount = 0`, `Q = −N ⟺ popcount = N`), now visible
     next to the exact singleton counts.
  6. Closed-numeral witnesses (non-vacuous): fiber and voltage counts at `N = 2`
     and `N = 4`, plus the two extreme `Q` rows at `N = 4`.

  ## What this does NOT license

  * **This is an exact finite-`N` counting statement.**  It claims **nothing**
    about any non-monotone class's asymptotic behaviour, **no** `o(N)` bound, **no**
    sublinear claim, and **no** highway / midpoint-word statement.
  * **Front B′ remains retired.**  `bp143_Q` is a linear re-encoding of the prefix
    popcount (`bp144_Q_eq_popcount`); these theorems only count the fibers of that
    re-encoding at each finite `N`, which is a *consequence* of — not a revival
    of — the retirement.  There is no new monotone-immune port signal here.

  ## Trust base

  Pure Lean 4 kernel: no `sorry`, no `admit`, no custom `axiom`, no `opaque`, no
  `native_decide`, no `Lean.ofReduceBool`, no `unsafe`, no `implemented_by`.
  Arithmetic is `omega`; closed numerals use `decide`.  `#print axioms` for every
  public theorem is printed at the bottom.
-/
import BP144TurnAnglePopcountIdentity
import Lean.Elab.Tactic.Omega

namespace LangtonsAnt.BP148

open LangtonsAnt
open LangtonsAnt.BP143
open LangtonsAnt.BP144

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

/-! ## 1. Definitions -/

/-- Pascal-recurrence binomial coefficient (this checkout has no `Nat.choose`). -/
def bp148_binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => bp148_binomial n k + bp148_binomial n (k + 1)

/-- Number of `true` entries in a binary list. -/
def bp148_countTrue : List Bool → Nat := List.countP (fun b : Bool => b)

/-- Canonical enumeration of all length-`N` binary words (lexicographic). -/
def bp148_words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bp148_words n).map (fun l => false :: l) ++ (bp148_words n).map (fun l => true :: l)

/-- Canonical infinite-word extension of a finite binary list (padded with `false`). -/
def bp148_extend (l : List Bool) : Nat → Bool := fun i => l.getD i false

/-- Exact popcount fiber: number of length-`N` words with exactly `p` black reads. -/
def bp148_fiberCount (N p : Nat) : Nat :=
  (bp148_words N).countP (fun l => decide (bp148_countTrue l = p))

/-- Exact port-voltage fiber: number of length-`N` words whose `bp143_Q` equals `q`. -/
def bp148_voltageFiber (N : Nat) (q : Int) : Nat :=
  (bp148_words N).countP (fun l => decide (bp143_Q (bp148_extend l) N = q))

/-! ## 2. Range / popcount structure lemmas -/

/-- `List.range (N+1)` is `0` followed by the successor-shifted range. -/
theorem bp148_range_succ_head (N : Nat) :
    List.range (N + 1) = 0 :: List.map (fun i => i + 1) (List.range N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
      calc
        List.range (N + 1 + 1) = List.range (N + 1) ++ [N + 1] := List.range_succ
        _ = (0 :: List.map (fun i => i + 1) (List.range N)) ++ [N + 1] := by rw [ih]
        _ = 0 :: (List.map (fun i => i + 1) (List.range N) ++ [N + 1]) := rfl
        _ = 0 :: List.map (fun i => i + 1) (List.range (N + 1)) := by
              rw [List.range_succ, List.map_append]; rfl

/-- First-element decomposition of the prefix popcount. -/
theorem bp148_popcount_cons (w : Nat → Bool) (N : Nat) :
    bp144_popcount w (N + 1) = (if w 0 then 1 else 0) + bp144_popcount (fun i => w (i + 1)) N := by
  unfold bp144_popcount
  rw [← List.countP_eq_length_filter]
  rw [← List.countP_eq_length_filter]
  rw [bp148_range_succ_head N]
  rw [List.countP_cons]
  rw [List.countP_map]
  change List.countP (fun i => w (i + 1)) (List.range N) + (if (w 0) = true then 1 else 0)
    = (if w 0 then 1 else 0) + List.countP (fun i => w (i + 1)) (List.range N)
  cases h : w 0 <;> simp <;> omega

/-- The bridge: `bp144_popcount` of the canonical extension equals the list popcount. -/
theorem bp148_extend_popcount (l : List Bool) :
    bp144_popcount (bp148_extend l) l.length = bp148_countTrue l := by
  induction l with
  | nil => simp [bp148_extend, bp148_countTrue, bp144_popcount]
  | cons b l ih =>
      rw [List.length_cons]
      rw [bp148_popcount_cons (bp148_extend (b :: l)) l.length]
      have h0 : (bp148_extend (b :: l)) 0 = b := by rw [bp148_extend, List.getD_cons_zero]
      have hs : (fun i => (bp148_extend (b :: l)) (i + 1)) = bp148_extend l := by
        funext i; rw [bp148_extend, List.getD_cons_succ, bp148_extend]
      rw [h0, hs, ih]
      rw [bp148_countTrue]
      rw [List.countP_cons]
      cases b <;> simp <;> omega

/-! ## 3. Binomial helper lemmas -/

/-- `bp148_binomial N 0 = 1`. -/
theorem bp148_binomial_zero_right (N : Nat) : bp148_binomial N 0 = 1 := by
  cases N <;> rfl

/-- `bp148_binomial 0 (k+1) = 0`. -/
theorem bp148_binomial_zero_succ (k : Nat) : bp148_binomial 0 (k + 1) = 0 := rfl

/-- `bp148_binomial N k = 0` whenever `N < k`. -/
theorem bp148_binomial_gt (N k : Nat) : N < k → bp148_binomial N k = 0 := by
  induction N generalizing k with
  | zero =>
      intro h
      cases k with
      | zero => omega
      | succ k => rfl
  | succ N ih =>
      intro h
      cases k with
      | zero => omega
      | succ k =>
          rw [bp148_binomial]
          have hk : N < k := by omega
          have hk1 : N < k + 1 := by omega
          rw [ih k hk, ih (k + 1) hk1]

/-- `bp148_binomial N N = 1`. -/
theorem bp148_binomial_self (N : Nat) : bp148_binomial N N = 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [bp148_binomial]
      rw [ih]
      rw [bp148_binomial_gt N (N + 1) (by omega)]

/-! ## 4. List count helpers -/

/-- `countTrue` of a `false`-headed word. -/
theorem bp148_countTrue_cons_false (l : List Bool) :
    bp148_countTrue (false :: l) = bp148_countTrue l := by
  simp [bp148_countTrue]

/-- `countTrue` of a `true`-headed word. -/
theorem bp148_countTrue_cons_true (l : List Bool) :
    bp148_countTrue (true :: l) = bp148_countTrue l + 1 := by
  simp [bp148_countTrue]

/-- `countP` congruence: two predicates agreeing on the elements of `l` count equally. -/
theorem bp148_countP_congr {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ a, a ∈ l → p a = q a) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.countP_cons, List.countP_cons]
      have ha : p a = q a := h a List.mem_cons_self
      rw [ha]
      have h' : ∀ a', a' ∈ l → p a' = q a' := by
        intro a' ha'
        exact h a' (List.mem_cons_of_mem a ha')
      rw [ih h']

/-- `countP` is zero when the predicate is `false` on every member (classical-free). -/
theorem bp148_countP_zero_of {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ a, a ∈ l → p a = false) : l.countP p = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have ha : p a = false := h a (List.mem_cons_self (a := a) (l := l))
      have hneg : ¬ p a = true := by
        intro h'
        rw [ha] at h'
        exact Bool.false_ne_true h'
      rw [List.countP_cons_of_neg hneg]
      have h' : ∀ a', a' ∈ l → p a' = false := by
        intro a' ha'
        exact h a' (List.mem_cons_of_mem a ha')
      rw [ih h']

/-- Every member of `bp148_words N` has length `N`. -/
theorem bp148_words_mem_length (N : Nat) : ∀ l, l ∈ bp148_words N → l.length = N := by
  induction N with
  | zero =>
      intro l hl
      simp [bp148_words] at hl
      subst l
      rfl
  | succ N ih =>
      intro l hl
      rw [bp148_words] at hl
      rw [List.mem_append] at hl
      rcases hl with hf | ht
      · rw [List.mem_map] at hf
        rcases hf with ⟨a, ha, hf⟩
        rw [← hf]
        rw [List.length_cons]
        rw [ih a ha]
      · rw [List.mem_map] at ht
        rcases ht with ⟨a, ha, ht⟩
        rw [← ht]
        rw [List.length_cons]
        rw [ih a ha]

/-! ## 5. The exact popcount fiber: binomial -/

/-- Pascal recurrence for `bp148_fiberCount` (first-bit split). -/
theorem bp148_fiberCount_succ (N p : Nat) :
    bp148_fiberCount (N + 1) p = bp148_fiberCount N p +
      (bp148_words N).countP (fun l => decide (bp148_countTrue l + 1 = p)) := by
  change (bp148_words (N + 1)).countP (fun l => decide (bp148_countTrue l = p))
    = (bp148_words N).countP (fun l => decide (bp148_countTrue l = p)) +
      (bp148_words N).countP (fun l => decide (bp148_countTrue l + 1 = p))
  rw [show bp148_words (N + 1) = (bp148_words N).map (fun l => false :: l) ++ (bp148_words N).map (fun l => true :: l) from rfl]
  rw [List.countP_append]
  rw [List.countP_map, List.countP_map]
  change (bp148_words N).countP (fun l => decide (bp148_countTrue (false :: l) = p)) +
          (bp148_words N).countP (fun l => decide (bp148_countTrue (true :: l) = p))
        = (bp148_words N).countP (fun l => decide (bp148_countTrue l = p)) +
          (bp148_words N).countP (fun l => decide (bp148_countTrue l + 1 = p))
  have hf : (fun l => decide (bp148_countTrue (false :: l) = p)) = (fun l => decide (bp148_countTrue l = p)) := by
    funext l; rw [bp148_countTrue_cons_false]
  have ht : (fun l => decide (bp148_countTrue (true :: l) = p)) = (fun l => decide (bp148_countTrue l + 1 = p)) := by
    funext l; rw [bp148_countTrue_cons_true]
  rw [hf, ht]

/-- **Main theorem.**  `bp148_fiberCount N p = bp148_binomial N p`, for every `N p`. -/
theorem bp148_fiberCount_eq_binomial (N p : Nat) :
    bp148_fiberCount N p = bp148_binomial N p := by
  induction N generalizing p with
  | zero =>
      cases p with
      | zero => decide
      | succ p =>
          rw [show bp148_binomial 0 (p + 1) = 0 from rfl]
          unfold bp148_fiberCount bp148_words
          rw [List.countP_cons, List.countP_nil]
          have hzero : bp148_countTrue [] = 0 := rfl
          have hdec : decide (bp148_countTrue [] = p + 1) = false := by
            apply decide_eq_false_iff_not.mpr
            intro h
            rw [hzero] at h
            exact Nat.succ_ne_zero p h.symm
          rw [hdec]
          simp
  | succ N ih =>
      cases p with
      | zero =>
          rw [bp148_fiberCount_succ]
          have hzero : (bp148_words N).countP (fun l => decide (bp148_countTrue l + 1 = 0)) = 0 := by
            apply bp148_countP_zero_of
            intro l hl
            apply decide_eq_false_iff_not.mpr
            intro h
            omega
          rw [hzero]
          rw [ih 0]
          rw [bp148_binomial_zero_right N]
          rw [bp148_binomial_zero_right (N + 1)]
      | succ p =>
          rw [bp148_fiberCount_succ]
          have hshift : (bp148_words N).countP (fun l => decide (bp148_countTrue l + 1 = p + 1))
              = (bp148_words N).countP (fun l => decide (bp148_countTrue l = p)) := by
            apply congrArg (fun P => (bp148_words N).countP P)
            funext l
            by_cases h : bp148_countTrue l = p
            · rw [h]
              simp
            · have hne : bp148_countTrue l + 1 ≠ p + 1 := by
                intro h'
                exact h (Nat.succ.inj h')
              have d1 : decide (bp148_countTrue l + 1 = p + 1) = false := decide_eq_false_iff_not.mpr hne
              have d2 : decide (bp148_countTrue l = p) = false := decide_eq_false_iff_not.mpr h
              rw [d1, d2]
          rw [hshift]
          change bp148_fiberCount N (p + 1) + bp148_fiberCount N p = bp148_binomial (N + 1) (p + 1)
          rw [ih (p + 1), ih p]
          rw [show bp148_binomial (N + 1) (p + 1) = bp148_binomial N p + bp148_binomial N (p + 1) from rfl]
          omega

/-! ## 6. The exact voltage fiber: same binomial, parity zero -/

/-- `Q = N − 2p` iff `popcount = p`, for words of length `N`. -/
theorem bp148_Q_eq_p_iff (l : List Bool) (N p : Nat) (hN : l.length = N) :
    bp143_Q (bp148_extend l) N = (N : Int) - 2 * (p : Int) ↔ bp148_countTrue l = p := by
  have hpc : bp144_popcount (bp148_extend l) N = bp148_countTrue l := by
    rw [← hN]
    exact bp148_extend_popcount l
  rw [bp144_Q_eq_popcount, hpc]
  constructor
  · intro h
    have hc : (bp148_countTrue l : Int) = (p : Int) := by omega
    exact_mod_cast hc
  · intro h
    rw [h]

/-- `Q ≡ N (mod 2)`, re-derived from `bp144_Q_eq_popcount`. -/
theorem bp148_Q_parity (w : Nat → Bool) (N : Nat) :
    (bp143_Q w N - (N : Int)) % 2 = 0 := by
  rw [bp144_Q_eq_popcount]
  omega

/-- **Voltage fiber cardinality.**  `bp148_voltageFiber N (N − 2p) = bp148_binomial N p`. -/
theorem bp148_voltageFiber_eq_binomial (N p : Nat) (hp : p ≤ N) :
    bp148_voltageFiber N ((N : Int) - 2 * (p : Int)) = bp148_binomial N p := by
  unfold bp148_voltageFiber
  have hpred : ∀ l, l ∈ bp148_words N →
      decide (bp143_Q (bp148_extend l) N = (N : Int) - 2 * (p : Int)) = decide (bp148_countTrue l = p) := by
    intro l hl
    have hN : l.length = N := bp148_words_mem_length N l hl
    by_cases h : bp148_countTrue l = p
    · have hQ : bp143_Q (bp148_extend l) N = (N : Int) - 2 * (p : Int) :=
        (bp148_Q_eq_p_iff l N p hN).2 h
      rw [decide_eq_true hQ, decide_eq_true h]
    · have hQ' : ¬ (bp143_Q (bp148_extend l) N = (N : Int) - 2 * (p : Int)) := by
        intro hQ
        exact h ((bp148_Q_eq_p_iff l N p hN).1 hQ)
      rw [decide_eq_false_iff_not.mpr hQ', decide_eq_false_iff_not.mpr h]
  rw [bp148_countP_congr (fun l => decide (bp143_Q (bp148_extend l) N = (N : Int) - 2 * (p : Int)))
      (fun l => decide (bp148_countTrue l = p)) (bp148_words N) hpred]
  exact bp148_fiberCount_eq_binomial N p

/-- **Wrong-parity voltage fibers are empty.**  If `q ≢ N (mod 2)` then the fiber is `0`. -/
theorem bp148_voltageFiber_parity_zero (N : Nat) (q : Int) (hq : (q - (N : Int)) % 2 ≠ 0) :
    bp148_voltageFiber N q = 0 := by
  unfold bp148_voltageFiber
  apply bp148_countP_zero_of
  intro l hl
  apply decide_eq_false_iff_not.mpr
  intro hQ
  have hp : (bp143_Q (bp148_extend l) N - (N : Int)) % 2 = 0 := bp148_Q_parity (bp148_extend l) N
  rw [hQ] at hp
  exact hq hp

/-! ## 7. Extremal corollaries and the BP146 iff -/

/-- `voltageFiber N N = 1`. -/
theorem bp148_voltageFiber_N (N : Nat) : bp148_voltageFiber N (N : Int) = 1 := by
  have h := bp148_voltageFiber_eq_binomial N 0 (Nat.zero_le N)
  have harg : (N : Int) - 2 * ((0 : Nat) : Int) = (N : Int) := by omega
  rw [harg] at h
  rw [bp148_binomial_zero_right N] at h
  exact h

/-- `voltageFiber N (−N) = 1`. -/
theorem bp148_voltageFiber_negN (N : Nat) : bp148_voltageFiber N (-(N : Int)) = 1 := by
  have h := bp148_voltageFiber_eq_binomial N N (Nat.le_refl N)
  have harg : (N : Int) - 2 * ((N : Nat) : Int) = -(N : Int) := by omega
  rw [harg] at h
  rw [bp148_binomial_self N] at h
  exact h

/-- `voltageFiber N 0 = bp148_binomial N (N/2)` for even `N`. -/
theorem bp148_voltageFiber_zero_even (N : Nat) (hN : N % 2 = 0) :
    bp148_voltageFiber N 0 = bp148_binomial N (N / 2) := by
  have h := bp148_voltageFiber_eq_binomial N (N / 2) (Nat.div_le_self N 2)
  have h2 : 2 * (N / 2) = N := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr hN)
  have h2i : 2 * ((N / 2 : Nat) : Int) = (N : Int) := by exact_mod_cast h2
  have harg : (N : Int) - 2 * ((N / 2 : Nat) : Int) = 0 := by omega
  rw [harg] at h
  exact h

/-- BP146's extremal iff, re-derived on this file's own proof tree (one corollary). -/
theorem bp148_Q_extremal_iff (w : Nat → Bool) (N : Nat) :
    (bp143_Q w N = (N : Int) ↔ bp144_popcount w N = 0) ∧
    (bp143_Q w N = -(N : Int) ↔ bp144_popcount w N = N) := by
  constructor
  · constructor
    · intro hQ
      rw [bp144_Q_eq_popcount] at hQ
      omega
    · intro hp
      rw [bp144_Q_eq_popcount, hp]
      omega
  · constructor
    · intro hQ
      rw [bp144_Q_eq_popcount] at hQ
      omega
    · intro hp
      rw [bp144_Q_eq_popcount, hp]
      omega

/-! ## 8. Closed-numeral witnesses (non-vacuous) -/

/-- Fiber witness: length-2 words with one `true` are `[F,T]`, `[T,F]`. -/
theorem bp148_witness_fiber_2_1 : bp148_fiberCount 2 1 = 2 := by decide

/-- Voltage witness: `N = 2, Q = 2 − 2·1 = 0` has two words. -/
theorem bp148_witness_voltage_2_0 : bp148_voltageFiber 2 0 = 2 := by decide

/-- Binomial witness: `C(4,2) = 6`. -/
theorem bp148_witness_binomial_4_2 : bp148_binomial 4 2 = 6 := by decide

/-- Fiber witness at `N = 4`: exactly six words with two `true`s. -/
theorem bp148_witness_fiber_4_2 : bp148_fiberCount 4 2 = 6 := by decide

/-- Extreme `Q` rows at `N = 4`. -/
theorem bp148_witness_Q_extremes :
    bp143_Q (fun _ => false) 4 = (4 : Int) ∧ bp143_Q (fun _ => true) 4 = -(4 : Int) := by
  decide

end LangtonsAnt.BP148

/-! ## Axiom audit -/

set_option format.width 200

#print axioms LangtonsAnt.BP148.bp148_range_succ_head
#print axioms LangtonsAnt.BP148.bp148_popcount_cons
#print axioms LangtonsAnt.BP148.bp148_extend_popcount
#print axioms LangtonsAnt.BP148.bp148_binomial_zero_right
#print axioms LangtonsAnt.BP148.bp148_binomial_zero_succ
#print axioms LangtonsAnt.BP148.bp148_binomial_gt
#print axioms LangtonsAnt.BP148.bp148_binomial_self
#print axioms LangtonsAnt.BP148.bp148_countTrue_cons_false
#print axioms LangtonsAnt.BP148.bp148_countTrue_cons_true
#print axioms LangtonsAnt.BP148.bp148_countP_congr
#print axioms LangtonsAnt.BP148.bp148_countP_zero_of
#print axioms LangtonsAnt.BP148.bp148_words_mem_length
#print axioms LangtonsAnt.BP148.bp148_fiberCount_succ
#print axioms LangtonsAnt.BP148.bp148_fiberCount_eq_binomial
#print axioms LangtonsAnt.BP148.bp148_Q_eq_p_iff
#print axioms LangtonsAnt.BP148.bp148_Q_parity
#print axioms LangtonsAnt.BP148.bp148_voltageFiber_eq_binomial
#print axioms LangtonsAnt.BP148.bp148_voltageFiber_parity_zero
#print axioms LangtonsAnt.BP148.bp148_voltageFiber_N
#print axioms LangtonsAnt.BP148.bp148_voltageFiber_negN
#print axioms LangtonsAnt.BP148.bp148_voltageFiber_zero_even
#print axioms LangtonsAnt.BP148.bp148_Q_extremal_iff
#print axioms LangtonsAnt.BP148.bp148_witness_fiber_2_1
#print axioms LangtonsAnt.BP148.bp148_witness_voltage_2_0
#print axioms LangtonsAnt.BP148.bp148_witness_binomial_4_2
#print axioms LangtonsAnt.BP148.bp148_witness_fiber_4_2
#print axioms LangtonsAnt.BP148.bp148_witness_Q_extremes
