import WidthLemmas

/-!
# Round 219 -- finite-window intercept bound for real consistent `(2,-2)` words

`a219_extract_probe.py` falsified the following candidates:

  * (A1) "eta is affine in an unbounded parameter with a nonzero slope" -- FALSE:
    `eta` takes finitely many values and is invariant under period lifts.
  * (A2) "a finite window forces the slope ordering" -- FALSE (the intercept can
    absorb an arbitrary slope gap on a bounded window).
  * (A4/B1) "tight edge = equal eta (or equal beta) on adjacent ranks" -- FALSE:
    adjacent same-class rank gaps are >= 8, and synthetic tables have
    differing-beta tight edges without a beta-conflict SCC.

The candidate that *survives* (A3) is the finite-window intercept bound: within
a single translation class of a consistent `(2,-2)` word, adjacent-rank `eta`
gaps are positive multiples of eight (`WidthLemmas.eta_gap_ge_eight`), so the
rank index `k` is bounded by `(eta window)/8`.  This is the finite replacement
for `A217.affine_slope_le`: no unbounded affine parameter is assumed, only a
minimum per-step growth and a finite window.

This module proves that bound purely in the kernel (no `sorry`, no `axiom`, no
`native_decide`, no Mathlib).  It closes option (a) of the round-218 handoff;
option (b) (direct tight-edge beta monotonicity) remains the extraction gap and
is *not* claimed here.
-/

namespace A219

open LangtonsAnt
open LangtonsAnt.WidthLemmas

/-! ## Generic finite-window min-gap telescoping (self-contained, `omega` only) -/

/-- `N` steps each of size at least `g` advance by at least `g * N`. -/
theorem min_gap_telescope {x : Nat → Int} (g : Int) (N : Nat)
    (h : ∀ k, k < N → g ≤ x (k+1) - x k) :
    g * (N : Int) ≤ x N - x 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hN : g ≤ x (N+1) - x N := h N (by omega)
      have ih' : g * (N : Int) ≤ x N - x 0 := ih (fun k hk => h k (by omega))
      rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
      omega

/-- Finite-window length bound: `N` steps of size at least `g` that stay inside
`[lo, hi]` satisfy `g * N ≤ hi - lo`.  No unbounded parameter is used. -/
theorem finite_window_bound {x : Nat → Int} (g lo hi : Int) (N : Nat)
    (h : ∀ k, k < N → g ≤ x (k+1) - x k)
    (hlo : lo ≤ x 0) (hhi : x N ≤ hi) :
    g * (N : Int) ≤ hi - lo := by
  have hsum := min_gap_telescope (x := x) g N h
  omega

/-! ## Real-word finite-window intercept bound for drift `(2,-2)` -/

/-- Within one translation class of a consistent `(2,-2)` word, the `k`-th
rank's `eta` exceeds the `0`-th rank's `eta` by at least `8 * k`.  This is the
finite-window intercept bound: the rank index is controlled by the `eta` window,
with no affine-slope assumption on `eta`. -/
theorem rankEta_cumulative_gap {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2))
    (t : Int) (r : Bool) (k : Nat) (hk : k < TwoCellDiagonal.classMult P w t r) :
    8 * (k : Int) ≤ rankEta P w t r k - rankEta P w t r 0 := by
  have hsum := min_gap_telescope (x := fun n => rankEta P w t r n) 8 k (by
    intro n hn
    have hg : ∃ q : Int, 0 < q ∧
        rankEta P w t r (n+1) - rankEta P w t r n = 8 * q :=
      adjacent_rankEta_gap h hd t r (by omega)
    obtain ⟨q, hq, he⟩ := hg
    omega)
  simpa using hsum

/-- Corollary: if the `eta` window from rank `0` to rank `k` is at most `W`,
then `8 * k ≤ W`.  Combined with a bound on the `eta` range, this bounds the
class multiplicity of any consistent `(2,-2)` word. -/
theorem rankEta_window_bound {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2))
    (t : Int) (r : Bool) (k : Nat) (W : Int)
    (hk : k < TwoCellDiagonal.classMult P w t r)
    (hwin : rankEta P w t r k - rankEta P w t r 0 ≤ W) :
    8 * (k : Int) ≤ W := by
  have hc := rankEta_cumulative_gap h hd t r k hk
  omega

end A219

#print axioms A219.min_gap_telescope
#print axioms A219.finite_window_bound
#print axioms A219.rankEta_cumulative_gap
#print axioms A219.rankEta_window_bound
