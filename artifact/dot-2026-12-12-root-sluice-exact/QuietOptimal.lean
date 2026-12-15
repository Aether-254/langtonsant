import QuietPrice

/-!
# The least positive denominator, not just a sufficient one

The fee Q(W)+1 is minimal for the unshifted lower bound
floor(n/d) ≤ black misses + black evictions on all windows.
Even restricting tests to finite initial boards of exactly C≥W
black sites and windows beginning at a=W does not lower it.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Exact
open Lexicon (mark)

def Prices (W d : Nat) :=
  ∀ s : State, ∀ a, W≤a → ∀ n,
    ((n/d : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n

def FiniteTest (W d C : Nat) :=
  ∀ f : FiniteState, f.black.Nodup → f.black.length=C → ∀ n,
    ((n/d : Nat) : Int) ≤ missCount f.toState W W n+evictionCount f.toState W W n

variable {W d C : Nat}

theorem sufficient (hW : 0<W) (hd : price W≤d) : Prices W d := by
  intro s a ha n
  exact Int.le_trans (Int.ofNat_le.mpr (Nat.div_le_div_left hd (paid_price hW).1))
    (event_bound s hW ha n)

theorem necessary (hW : 0<W) (hd : 0<d) (h : FiniteTest W d C) :
    restricted W C<d := by
  apply (deadline hW).mp
  intro f hn hc hz
  have ht := h f hn hc d
  rw [Nat.div_self hd,←Lexicon.events,hz] at ht
  omega

theorem finite_optimal (hW : 0<W) (hd : 0<d) (hc : W≤C) :
    FiniteTest W d C ↔ price W≤d := by
  constructor
  · intro h
    have ht := necessary hW hd h
    rw [saturated hc] at ht
    exact ht
  · intro h f _ _ n
    exact sufficient hW h f.toState W (Nat.le_refl _) n

theorem optimal (hW : 0<W) (hd : 0<d) : Prices W d ↔ price W≤d := by
  constructor
  · intro h
    exact (finite_optimal hW hd (Nat.le_refl W)).mp
      (fun f _ _ n => h f.toState W (Nat.le_refl _) n)
  · exact sufficient hW

theorem first : Q 1=1 ∧ price 1=2 := by
  let f : FiniteState := ⟨[(0,0)],(0,0),.south⟩
  have hz : mark f.toState 1 1 1=0 := by decide
  have hl := bounded (by decide) (Nat.le_refl _) hz
  have hu := limit (W:=1) (by decide)
  rw [TwoWay.one.1] at hu
  unfold price
  omega

theorem second : Q 2=2 ∧ price 2=3 := by
  have hl := bounded (by decide) (Nat.le_refl _) TwoWay.two_quiet
  have hu := limit (W:=2) (by decide)
  rw [TwoWay.two.1] at hu
  unfold price
  omega

end LangtonsAnt.BlackCountBound.Sluice.Exact
