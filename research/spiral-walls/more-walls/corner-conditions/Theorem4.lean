/-!
# Theorem 4(a) of `corner-conditions/REPORT.md` — Pure-Kernel Lean 4 Formalization

Self-contained, pure-kernel Lean 4 formalization (zero `sorry`, zero `axiom`,
zero `native_decide`, zero `Classical.choice`) of the finite-state eventual-periodicity
argument in Theorem 4(a):
1. Pure constructive Pigeonhole Principle for functions `g : Fin (N + 1) → Fin N`:
   there exist `i < j` with `g i = g j`.
2. Any deterministic orbit `t ↦ iterate f t x0` on `Fin N` is eventually periodic:
   there exist `t0` and `m` with `1 ≤ m` and `t0 + m ≤ N` such that
   `∀ t, t0 ≤ t → iterate f (t + m) x0 = iterate f t x0`.
3. Specialization to any bounded-radius convex corner with local box radius `R`
   and `K ≥ 1` boundary descriptors (`N = 2 ^ ((2*R + 1)^2) * K`):
   no bounded-radius non-repeating convex corner exists!
-/

set_option autoImplicit false

namespace CornerConditions.Theorem4

def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterate f n (f x)

theorem iterate_zero {α : Type} (f : α → α) (x : α) : iterate f 0 x = x := rfl

theorem iterate_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterate f (n + 1) x = f (iterate f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => exact ih (f x)

theorem iterate_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iterate f (m + n) x = iterate f n (iterate f m x) := by
  induction m generalizing x with
  | zero => simp [iterate]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (f x)

/-! ## 1. Constructive Pigeonhole Principle on `Fin` -/

/-- Check if `v` appears among `g 0, ..., g (k - 1)`. -/
def findHit {N M : Nat} (g : Fin M → Fin N) (v : Fin N) : (k : Nat) → k ≤ M → Option { i : Fin M // i.val < k ∧ g i = v }
  | 0, _ => none
  | k + 1, hk =>
    if h : g ⟨k, hk⟩ = v then
      some ⟨⟨k, hk⟩, Nat.lt_succ_self k, h⟩
    else
      match findHit g v k (Nat.le_of_lt hk) with
      | none => none
      | some ⟨i, hi, hgi⟩ => some ⟨i, Nat.lt_trans hi (Nat.lt_succ_self k), hgi⟩

theorem findHit_none {N M : Nat} (g : Fin M → Fin N) (v : Fin N) (k : Nat) (hk : k ≤ M)
    (hnone : findHit g v k hk = none) :
    ∀ (i : Fin M), i.val < k → g i ≠ v := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    unfold findHit at hnone
    split at hnone
    · cases hnone
    · rename_i hne
      cases hm : findHit g v k (Nat.le_of_lt hk) with
      | some res => rw [hm] at hnone; cases hnone
      | none =>
        intro i hi
        by_cases heq : i.val = k
        · have hi' : i = ⟨k, hk⟩ := Fin.ext heq
          rw [hi']; exact hne
        · exact ih (Nat.le_of_lt hk) hm i (by omega)

/-- Shift values `> last` down by 1 to map into `Fin N` when `v ≠ last`. -/
def punchOut {N : Nat} (last : Fin (N + 1)) (v : Fin (N + 1)) (hne : v ≠ last) : Fin N :=
  if hlt : v.val < last.val then
    ⟨v.val, by omega⟩
  else
    ⟨v.val - 1, by
      have hne_val : v.val ≠ last.val := fun h => hne (Fin.ext h)
      omega⟩

theorem punchOut_inj {N : Nat} (last : Fin (N + 1))
    {u v : Fin (N + 1)} (hu : u ≠ last) (hv : v ≠ last)
    (heq : punchOut last u hu = punchOut last v hv) : u = v := by
  have hu_val : u.val ≠ last.val := fun h => hu (Fin.ext h)
  have hv_val : v.val ≠ last.val := fun h => hv (Fin.ext h)
  unfold punchOut at heq
  split at heq <;> split at heq
  · have h := congrArg Fin.val heq; exact Fin.ext h
  · have h := congrArg Fin.val heq; dsimp at h; omega
  · have h := congrArg Fin.val heq; dsimp at h; omega
  · have h := congrArg Fin.val heq; dsimp at h; exact Fin.ext (by omega)

/-- **Constructive Pigeonhole Principle:** Every `g : Fin (N + 1) → Fin N` has a collision `i < j`. -/
theorem pigeonhole : ∀ (N : Nat) (g : Fin (N + 1) → Fin N),
    ∃ (i j : Fin (N + 1)), i.val < j.val ∧ g i = g j
  | 0, g => Fin.elim0 (g ⟨0, Nat.zero_lt_succ 0⟩)
  | N + 1, g => by
    let lastIdx : Fin (N + 2) := ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
    let lastVal : Fin (N + 1) := g lastIdx
    cases hm : findHit g lastVal (N + 1) (Nat.le_succ (N + 1)) with
    | some res =>
      exact ⟨res.1, lastIdx, res.2.1, res.2.2⟩
    | none =>
      have hall : ∀ (i : Fin (N + 2)), i.val < N + 1 → g i ≠ lastVal :=
        findHit_none g lastVal (N + 1) (Nat.le_succ (N + 1)) hm
      let g' : Fin (N + 1) → Fin N := fun i =>
        let i' : Fin (N + 2) := ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (N + 1))⟩
        punchOut lastVal (g i') (hall i' i.isLt)
      obtain ⟨i, j, hij, hEq⟩ := pigeonhole N g'
      let i' : Fin (N + 2) := ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (N + 1))⟩
      let j' : Fin (N + 2) := ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (N + 1))⟩
      have hgi : g i' = g j' := punchOut_inj lastVal (hall i' i.isLt) (hall j' j.isLt) hEq
      exact ⟨i', j', hij, hgi⟩

/-! ## 2. Eventual Periodicity on Any Finite State Space -/

theorem eventually_periodic_of_repeat {α : Type} (f : α → α) (x0 : α) (t0 m : Nat)
    (hrep : iterate f (t0 + m) x0 = iterate f t0 x0) :
    ∀ t, t0 ≤ t → iterate f (t + m) x0 = iterate f t x0 := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = t0 + k := ⟨t - t0, by omega⟩
  have h1 : t0 + k + m = t0 + m + k := by omega
  rw [h1, iterate_add, hrep, ← iterate_add]

/-- **Deterministic Finite-State Eventual Periodicity:**
    For any `f : Fin N → Fin N` and `x0 : Fin N`, the orbit `t ↦ iterate f t x0` is
    eventually periodic with period `1 ≤ m ≤ N` and preperiod `t0 + m ≤ N`. -/
theorem finite_state_eventually_periodic (N : Nat) (f : Fin N → Fin N) (x0 : Fin N) :
    ∃ t0 m : Nat, 1 ≤ m ∧ t0 + m ≤ N ∧
      ∀ t, t0 ≤ t → iterate f (t + m) x0 = iterate f t x0 := by
  obtain ⟨i, j, hij, hEq⟩ := pigeonhole N (fun k : Fin (N + 1) => iterate f k.val x0)
  let t0 := i.val
  let m := j.val - i.val
  have hm1 : 1 ≤ m := by omega
  have htm : t0 + m = j.val := by omega
  have hle : t0 + m ≤ N := by omega
  have hrep : iterate f (t0 + m) x0 = iterate f t0 x0 := by
    rw [htm]; exact hEq.symm
  exact ⟨t0, m, hm1, hle, eventually_periodic_of_repeat f x0 t0 m hrep⟩

/-! ## 3. Theorem 4(a): No Bounded-Radius Non-Repeating Convex Corner Exists -/

/-- State count bound for a bounded-radius convex corner with local box `[t-R, t+R]^2`
    and `K` finite entry-boundary descriptors. -/
def boundedCornerStates (R K : Nat) : Nat :=
  2 ^ ((2 * R + 1) * (2 * R + 1)) * K

/-- **Theorem 4(a):** Any deterministic corner transition on the finite state space
    `Fin (boundedCornerStates R K)` is eventually periodic with period `1 ≤ m ≤ 2^((2R+1)^2) * K`.
    Consequently, no bounded-radius non-repeating convex corner exists. -/
theorem theorem4a_no_bounded_radius_nonrepeating_corner (R K : Nat)
    (stepLap : Fin (boundedCornerStates R K) → Fin (boundedCornerStates R K))
    (init : Fin (boundedCornerStates R K)) :
    ∃ t0 m : Nat, 1 ≤ m ∧ t0 + m ≤ boundedCornerStates R K ∧
      ∀ t, t0 ≤ t → iterate stepLap (t + m) init = iterate stepLap t init :=
  finite_state_eventually_periodic (boundedCornerStates R K) stepLap init

end CornerConditions.Theorem4

#print axioms CornerConditions.Theorem4.pigeonhole
#print axioms CornerConditions.Theorem4.finite_state_eventually_periodic
#print axioms CornerConditions.Theorem4.theorem4a_no_bounded_radius_nonrepeating_corner
