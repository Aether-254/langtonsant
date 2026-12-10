import A304CutFreeClosedFormEight

/-!
  A306RefuteCutFreeCountingObligation — Front A, round 35, lane P1 (single owned file).

  REFUTATION OF THE GENERAL `C < 2` COUNTING OBLIGATION for the *uniform*
  transport of A296, using the exact closed form `172 · 2^(L-8)` proved in A304.

  The obligation (read verbatim from A296's source, NOT from memory) is

      def a296_cutFreeCountingObligation : Prop :=
        ∃ (a b : Nat), b > 0 ∧ a < 2 * b ∧
          ∀ (n L : Nat), (a296_cutFreeList n L).length * b ^ L ≤ a ^ L

  i.e. "there is a rational rate `C = a/b < 2` (written in `Nat` as `b > 0 ∧
  a < 2*b`) such that for every `(n, L)` the cut-free census times `b^L` is at
  most `a^L`".  This file proves `¬ a296_cutFreeCountingObligation`: for the
  uniform transport there is NO such `C < 2`, because at `n = 5` the census is
  exactly `172 · 2^(L-8)` for `L ≥ 8`, whose growth rate is exactly `2`.

  THE EXPLICIT (NON-ARCHIMEDEAN-ABSTRACT) WITNESS.  For any `b > 0` and
  `a < 2*b`, take `L = max 8 (2*b)`.  Writing `c = 2*b`, `d = 2*b - 1` (so
  `c = d + 1` and `a ≤ d`), a single binomial step

      c^L = (d+1)^L ≥ d^L + L·d^(L-1)          (L ≥ 1)

  together with the linear fact `43·L > 21·d` (which follows from `8 ≤ L` and
  `d ≤ L`) gives

      43·c^L > 64·d^L ≥ 64·a^L,

  and since `43·c^L = 43·2^L·b^L = 64 · (172 · 2^(L-8) · b^L)` (because
  `43·2^8 = 2752/…`, concretely `43·256 = 64·172 = 11008`), one gets

      172 · 2^(L-8) · b^L > a^L.

  No `Real`, no `exists_pow_gt`, no analysis; everything is `Nat`-level.

  SHARPNESS (why the threshold is exactly `43/64`).  At `C = 2` exactly
  (`a = 2*b`, i.e. NOT `a < 2*b`) the bound NEVER breaks:

      172 · 2^(L-8) · b^L ≤ (2·b)^L   ⟺   172 · 2^(L-8) ≤ 2^L   ⟺   172 ≤ 256.

  So `a306_sharp_threshold` is also a theorem, showing the refutation is sharp:
  the plateau density `43/64 = 172/256 < 1` is exactly the number that makes a
  rate-`2` bound true but every rate `< 2` bound false.

  TIER: KERNEL.  Every `theorem` below is printed.  `#print axioms` reports at
  most `[propext, Quot.sound]` (the omega base), and the pure-`decide` witness
  `a306_refutation_instance_L8` depends on NO axioms at all.  There is no
  `sorry`, no custom `axiom`, no `native_decide`, no `Lean.ofReduceBool`, no
  `Lean.trustCompiler`, no `Classical.choice`.

  WHAT THIS DOES **NOT** LICENSE — see the final section.
-/

namespace LangtonsAnt.A306

open LangtonsAnt
open LangtonsAnt.A296
open LangtonsAnt.A297
open LangtonsAnt.A304

set_option linter.unusedVariables false

/-! ### 1. Small `Nat` power facts (no `Real`, no analysis) -/

/-- For `L ≥ 1`, `d · d^(L-1) = d^L` (the recursive step of `Nat.pow`). -/
theorem a306_pow_succ_mul (d L : Nat) (hL : 1 ≤ L) : d * d^(L-1) = d^L := by
  have hsucc : d * d^(L-1) = d^((L-1).succ) :=
    (Nat.pow_succ' (m := d) (n := L-1)).symm
  rw [hsucc]
  rw [show (L-1).succ = L by omega]
#print axioms LangtonsAnt.A306.a306_pow_succ_mul

/-- **The binomial step.**  For every `d, m`, `(d+1)^(m+1) ≥ d^(m+1) + (m+1)·d^m`.
This is the single nonlinear fact the refutation needs, proved by plain
induction over `m` (no `ring`, no `nlinarith`). -/
theorem a306_binom (d m : Nat) :
    d^(m+1) + (m+1) * d^m ≤ (d+1)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hmul := Nat.mul_le_mul_right (d+1) ih
      have hpow2 : (d+1)^(m+1) * (d+1) = (d+1)^(m+2) := rfl
      rw [hpow2] at hmul
      have hgoal : d^(m+2) + (m+2)*d^(m+1) ≤ (d^(m+1) + (m+1)*d^m) * (d+1) := by
        have hRHS : (d^(m+1) + (m+1)*d^m) * (d+1)
            = d^(m+2) + (m+2)*d^(m+1) + (m+1)*d^m := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
          rw [show d^(m+1) * d = d^(m+2) by rfl]
          rw [Nat.mul_assoc]
          rw [show d^m * d = d^(m+1) by rfl]
          have hm2 : (m+2) * d^(m+1) = (m+1) * d^(m+1) + d^(m+1) := by
            rw [show m+2 = (m+1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          rw [hm2]
          ac_rfl
        rw [hRHS]
        exact Nat.le_add_right _ _
      exact Nat.le_trans hgoal hmul
#print axioms LangtonsAnt.A306.a306_binom

/-- **The binomial step, `L`-form.**  For `L ≥ 1`, `(d+1)^L ≥ d^L + L·d^(L-1)`. -/
theorem a306_add_one_pow_ge (d L : Nat) (hL : 1 ≤ L) :
    d^L + L * d^(L-1) ≤ (d+1)^L := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hL
  subst L
  rw [show (1+m) - 1 = m by omega]
  rw [Nat.add_comm 1 m]
  exact a306_binom d m
#print axioms LangtonsAnt.A306.a306_add_one_pow_ge

/-! ### 2. The explicit Archimedean witness `L = max 8 (2*b)` -/

/-- **The explicit growth-over-run witness.**  For every `b > 0` and `a < 2*b`
there is an `L ≥ 8` (explicitly `L = max 8 (2*b)`) with
`172 · 2^(L-8) · b^L > a^L`.  This is the single point where the rate-2 closed
form outruns the hypothesized rate `< 2` bound.  TIER: KERNEL. -/
theorem a306_exists_L_gt {a b : Nat} (hb : 0 < b) (hab : a < 2*b) :
    ∃ L, 8 ≤ L ∧ 172 * 2^(L-8) * b^L > a^L := by
  let L := max 8 (2*b)
  let c := 2*b
  let d := 2*b - 1
  refine ⟨L, Nat.le_max_left 8 (2*b), ?_⟩
  have hL8 : 8 ≤ L := Nat.le_max_left 8 (2*b)
  have hL1 : 1 ≤ L := by omega
  have hdpos : 0 < d := by
    unfold d
    omega
  have hcdef : c = d + 1 := by
    unfold c d
    omega
  have had : a ≤ d := by
    unfold d
    omega
  have hpow : a^L ≤ d^L := Nat.pow_le_pow_left had L
  have hbinom : d^L + L*d^(L-1) ≤ c^L := by
    rw [hcdef]
    exact a306_add_one_pow_ge d L hL1
  have h43 : 43 * L > 21 * d := by
    omega
  have h43Lmul : 43 * (d^L + L*d^(L-1)) ≤ 43 * c^L :=
    Nat.mul_le_mul_left 43 hbinom
  have h43Lmul' : 43*d^L + 43*L*d^(L-1) ≤ 43*c^L := by
    rw [Nat.mul_add] at h43Lmul
    simpa [Nat.mul_assoc] using h43Lmul
  have h21lt : 21 * d^L < 43 * L * d^(L-1) := by
    have h21d : 21 * d < 43 * L := by omega
    have hpos : 0 < d^(L-1) := Nat.one_le_pow (L-1) d hdpos
    have hlt := Nat.mul_lt_mul_of_pos_right h21d hpos
    rw [Nat.mul_assoc] at hlt
    rw [a306_pow_succ_mul d L hL1] at hlt
    exact hlt
  have h64lt : 64 * d^L < 43 * c^L := by
    have hleft : 64 * d^L < 43*d^L + 43*L*d^(L-1) := by
      calc
        64 * d^L = 43*d^L + 21*d^L := by omega
        _ < 43*d^L + 43*L*d^(L-1) := by
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
            (Nat.add_lt_add_right h21lt (43*d^L))
    exact Nat.lt_of_lt_of_le hleft h43Lmul'
  have hid : 64 * (172 * 2^(L-8) * b^L) = 43 * c^L := by
    have hconst : 43 * 2^8 = 64 * 172 := by decide
    have h2L : 2^L = 2^8 * 2^(L-8) := by
      rw [← Nat.pow_add]
      rw [show 8 + (L-8) = L by omega]
    calc
      64 * (172 * 2^(L-8) * b^L)
          = (64 * 172) * 2^(L-8) * b^L := by ac_rfl
      _ = (43 * 2^8) * 2^(L-8) * b^L := by rw [← hconst]
      _ = 43 * (2^8 * 2^(L-8)) * b^L := by ac_rfl
      _ = 43 * 2^L * b^L := by rw [← h2L]
      _ = 43 * (2^L * b^L) := by ac_rfl
      _ = 43 * (2*b)^L := by rw [← Nat.mul_pow]
      _ = 43 * c^L := rfl
  have h64X : 64 * d^L < 64 * (172 * 2^(L-8) * b^L) := by
    rw [hid]
    exact h64lt
  have hdltX : d^L < 172 * 2^(L-8) * b^L := by
    omega
  exact Nat.lt_of_le_of_lt hpow hdltX
#print axioms LangtonsAnt.A306.a306_exists_L_gt

/-! ### 3. The refutation of the counting obligation -/

/-- **The counting obligation is false.**  Substituting the `n = 5` closed form
`172 · 2^(L-8)` (A304) into the universal quantifier and applying the explicit
witness `a306_exists_L_gt` contradicts the hypothesized `C < 2` bound.
TIER: KERNEL. -/
theorem a306_cutFreeCountingObligation_false :
    ¬ a296_cutFreeCountingObligation := by
  intro h
  rcases h with ⟨a, b, hb, hab, hbound⟩
  rcases a306_exists_L_gt hb hab with ⟨L, hL8, hgt⟩
  have hclosed : (a296_cutFreeList 5 L).length = 172 * 2^(L-8) :=
    a304_cutFree_count_general L hL8
  have hbound5 := hbound 5 L
  rw [hclosed] at hbound5
  exact (Nat.not_le_of_gt hgt) hbound5
#print axioms LangtonsAnt.A306.a306_cutFreeCountingObligation_false

/-! ### 4. Sharpness: rate exactly `2` never breaks -/

/-- **The threshold is sharp.**  At `C = 2` (`a = 2*b`, which is NOT `a < 2*b`)
the bound `172 · 2^(L-8) · b^L ≤ (2·b)^L` holds for every `L ≥ 8`, because it is
exactly `172 ≤ 256`.  This shows the plateau density `43/64 = 172/256` is the
sharp constant: any rate `< 2` is refuted, the rate `2` itself is not.
TIER: KERNEL. -/
theorem a306_sharp_threshold (b L : Nat) (hL : 8 ≤ L) :
    172 * 2^(L-8) * b^L ≤ (2*b)^L := by
  have h172 : 172 * 2^(L-8) ≤ 2^L := by
    have hbase : 172 ≤ 2^8 := by decide
    have hmul := Nat.mul_le_mul_right (2^(L-8)) hbase
    rw [← Nat.pow_add] at hmul
    rwa [show 8 + (L-8) = L by omega] at hmul
  have hfin := Nat.mul_le_mul_right (b^L) h172
  rw [← Nat.mul_pow] at hfin
  exact hfin
#print axioms LangtonsAnt.A306.a306_sharp_threshold

/-! ### 5. Explicit nonempty (non-vacuous) witnesses -/

/-- **Explicit decidable instance.**  With `(a, b) = (1, 1)` the rate is `C = 1
< 2` and at `L = 8` the closed form `172 · 2^(L-8) · 1^L = 172` already exceeds
`1^L = 1`.  This is a closed-constant witness, decided by the kernel with NO
axioms at all (see `#print axioms`). -/
theorem a306_refutation_instance_L8 :
    ∃ L, L ≤ 12 ∧ 172 * 2^(L-8) * 1^L > 1^L := by
  refine ⟨8, by decide, by decide⟩
#print axioms LangtonsAnt.A306.a306_refutation_instance_L8

/-- **Inhabited refutation.**  There *exists* a pair `(a, b) = (1, 1)`
satisfying the obligation's own hypotheses (`b > 0`, `a < 2*b`) whose universal
bound is violated at `(n, L) = (5, 8)` (where the census is `172`, from A297).
This is the concrete witness that the refutation is non-vacuous.
TIER: KERNEL. -/
theorem a306_refutation_inhabited :
    ∃ a b, b > 0 ∧ a < 2*b ∧
      ¬ (∀ n L, (a296_cutFreeList n L).length * b^L ≤ a^L) := by
  refine ⟨1, 1, by decide, by decide, ?_⟩
  intro h
  have hc := h 5 8
  rw [a297_cutFree_count_L8] at hc
  simp at hc
#print axioms LangtonsAnt.A306.a306_refutation_inhabited

/-! ### 6. What this does NOT license

  * No trajectory, highway, or density-of-states conclusion about the ant is
    made; everything here is closed-block combinatorics over the *uniform*
    transport `a296_toBlock` (interleave even/odd columns, replicate the row
    four times).
  * The refutation `¬ a296_cutFreeCountingObligation` is a statement about THAT
    uniform transport only.  It does NOT claim that a `C < 2` counting law is
    false for some other (richer) word→block map; the richer map is untouched.
  * The closed form `172 · 2^(L-8)` is licensed ONLY for `n = 5` and `L ≥ 8`
    (A304).  No closed form is claimed for `n ≠ 5` or for `L < 8`.
  * `a306_sharp_threshold` shows rate `2` is not violated; it does NOT by itself
    assert the census achieves any particular density on a richer transport.
  * The explicit witness `L = max 8 (2*b)` is a sufficient (not minimal)
    choice; it is given to make the argument constructive, not to bound the
    smallest violating `L`.
-/

/-! ### 7. Axiom audit (one line per theorem above) -/

-- (already printed inline after each theorem)

end LangtonsAnt.A306
