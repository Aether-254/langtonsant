import A211QuotientPotential

/-!
# Round 220 -- port-matching cycle ratio `beta = n_C / t_C` and `QWalk beta`

`a220_port_probe.py` decided the two round-219 handoff mechanisms on data:

  * (A / real word) the period-level directed port matching of any consistent
    drift-`(2,-2)` word is a single `P`-cycle whose layer shift is `0`
    (`layer (2,-2) = 0`), so `beta = n_C / t_C` is UNDEFINED there.  FALSIFIED.
  * (B1 / H1) a single tight adjacent-rank edge is NOT always a
    beta-nondecreasing (`QWalk beta`, budget-0) arc: the synthetic tables have
    tight edges with `beta u > beta v`.  FALSIFIED.
  * (B0 / B2 / B3) what survives is: (B0) `beta = n_C / t_C` is exactly the
    value making the matching offset `sum (1 - beta * dt)` close; (B2) the
    matching-induced spatial potential `phi` DOES admit tight rank ties; (B3)
    a beta *conflict* enters only through mutual reachability (an SCC), not a
    single differing-beta tight edge.

This module proves the surviving pure-kernel algebraic core, with no `sorry`,
no `axiom`, no `native_decide`, and no Mathlib (only `Std` via `A211`):

  1. `cycle_ratio_offset_closes` -- `beta * t = n` forces the accumulated
     offset `sum_k (1 - beta * dt k)` around a length-`n` matching cycle to
     close to zero (and its converse `ratio_of_offset_closes`), i.e.
     `beta = n/t` is characterized by offset closure.
  2. `cycle_ratio_unique` -- when the cycle's layer shift `t` is nonzero, the
     cycle ratio is the unique integer `beta` with that closure.
  3. `qwalk_beta_nonneg_edge` / `qwalk_beta_cycle_constant` -- a closed
     beta-nondecreasing walk (`QWalk beta` with budget 0 on every arc) forces
     `beta` to be constant along the cycle: this is the pure-kernel form of
     "different `beta = n_C/t_C` on two mutually-reachable cycles is a
     contradiction" (A216's SCC conflict), which is the mechanism that actually
     survives.
-/

namespace A220

open A211

/-! ## 1. `beta = n_C/t_C` is characterized by offset closure -/

/-- `beta * t = n` forces the matching offset `off` (with steps
`off(k+1)-off k = 1 - beta*dt k`) to close over a length-`n` cycle whose total
layer shift `pref dt n` equals `t`. -/
theorem cycle_ratio_offset_closes (beta t : Int) (n : Nat) (dt off : Nat → Int)
    (hstep : ∀ k, off (k+1) - off k = 1 - beta * dt k)
    (hsum : pref dt n = t) (hratio : beta * t = (n : Int)) :
    off n - off 0 = 0 := by
  have h := arc_budget dt off 1 beta hstep n
  rw [hsum] at h
  rw [hratio] at h
  omega

/-- Converse: if the matching offset closes, then `beta * t = n`. -/
theorem ratio_of_offset_closes (beta t : Int) (n : Nat) (dt off : Nat → Int)
    (hstep : ∀ k, off (k+1) - off k = 1 - beta * dt k)
    (hsum : pref dt n = t) (hclose : off n - off 0 = 0) :
    beta * t = (n : Int) := by
  have h := arc_budget dt off 1 beta hstep n
  rw [hsum] at h
  rw [hclose] at h
  omega

/-- Combined: `beta * t = n` iff the matching offset closes. -/
theorem ratio_iff_offset_closes (beta t : Int) (n : Nat) (dt off : Nat → Int)
    (hstep : ∀ k, off (k+1) - off k = 1 - beta * dt k)
    (hsum : pref dt n = t) :
    (beta * t = (n : Int)) ↔ off n - off 0 = 0 := by
  constructor
  · exact cycle_ratio_offset_closes beta t n dt off hstep hsum
  · exact ratio_of_offset_closes beta t n dt off hstep hsum

/-- When the cycle's layer shift `t` is nonzero, the ratio is unique. -/
theorem cycle_ratio_unique (beta beta' t : Int) (n : Nat) (dt off off' : Nat → Int)
    (ht : t ≠ 0)
    (hsum : pref dt n = t)
    (hstep : ∀ k, off (k+1) - off k = 1 - beta * dt k)
    (hstep' : ∀ k, off' (k+1) - off' k = 1 - beta' * dt k)
    (hclose : off n - off 0 = 0) (hclose' : off' n - off' 0 = 0) :
    beta = beta' := by
  have hb := ratio_of_offset_closes beta t n dt off hstep hsum hclose
  have hb' := ratio_of_offset_closes beta' t n dt off' hstep' hsum hclose'
  have hdiff : (beta - beta') * t = 0 := by
    rw [Int.sub_mul, hb, hb']
    omega
  have hz : beta - beta' = 0 := by
    exact (Int.mul_eq_zero.mp hdiff).resolve_right ht
  omega

/-! ## 2. Closed beta-nondecreasing walks force constant beta -/

/-- `beta u ≤ beta v` is exactly a single budget-`0` `QWalk beta` arc. -/
theorem qwalk_beta_nonneg_edge {V : Type} {beta : V → Int} {u v : V}
    (h : beta u ≤ beta v) : QWalk beta u v 0 := by
  have he : 0 ≤ beta v - beta u := by omega
  exact QWalk.cons he (QWalk.nil v)

/-- A length-`n` closed walk whose every arc is a budget-`0` `QWalk beta` arc
forces `beta` to be constant along the walk.  (This is the pure-kernel form of
the SCC conflict: two mutually reachable cycles with different `n_C/t_C`
ratios contradict.) -/
theorem qwalk_beta_cycle_constant {V : Type} {beta : V → Int} {a : Nat → V} (n : Nat)
    (hclose : a n = a 0)
    (harc : ∀ k, k < n → QWalk beta (a k) (a (k+1)) 0) :
    ∀ k, k ≤ n → beta (a k) = beta (a 0) := by
  have hs : ∀ k, k < n → beta (a k) ≤ beta (a (k+1)) := by
    intro k hk
    have hw := walk_bound (harc k hk)
    omega
  intro k hk
  have hle := monotone_of_steps (fun i => beta (a i)) n hs 0 k (by omega) hk
  have hle' := monotone_of_steps (fun i => beta (a i)) n hs k n hk (by omega)
  have htop : beta (a n) = beta (a 0) := by rw [hclose]
  rw [htop] at hle'
  omega

/-- Corollary: a closed `QWalk beta` cycle carrying a *positive* total budget is
impossible (specializing `positive_cycle_impossible` to the beta potential). -/
theorem beta_positive_cycle_impossible {V : Type} {beta : V → Int} {a : V} {s : Int}
    (h : QWalk beta a a s) (hp : 0 < s) : False := by
  exact positive_cycle_impossible h hp

end A220

#print axioms A220.cycle_ratio_offset_closes
#print axioms A220.ratio_of_offset_closes
#print axioms A220.ratio_iff_offset_closes
#print axioms A220.cycle_ratio_unique
#print axioms A220.qwalk_beta_nonneg_edge
#print axioms A220.qwalk_beta_cycle_constant
#print axioms A220.beta_positive_cycle_impossible
