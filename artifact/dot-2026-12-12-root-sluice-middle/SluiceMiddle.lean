import SluiceTwoDiscount

/-!
# Two-ended bounds for black cache events

The exact dictionary bound here is cost W = |interior W|+2.
Its closed upper estimate subtracts a further 2^floor((W−1)/2)−1
from the one-ended rounded denominator.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.TwoWay
open Lexicon (drift liveDelta)

def swift (W : Nat) := rounded W+1-2^((W-1)/2)

variable {s : State} {W a n N : Nat}

theorem ordering (hW : 0<W) :
    2≤cost W ∧ cost W≤swift W ∧ swift W≤rounded W := by
  have hi := power hW
  have hh := cost_positive W
  have hd := cost_exact W
  have hr := (bounds hW).2.1
  have ht : 0<2^((W-1)/2) := Nat.pow_pos (by decide)
  unfold swift
  omega

theorem closed_discount (hW : 3≤W) : swift W<rounded W := by
  have hp : 2^1≤2^((W-1)/2) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht := ordering (W:=W) (by omega)
  unfold swift at *
  omega

theorem closed_bound (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/swift W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n := by
  have hp : 0<cost W := Nat.lt_of_lt_of_le (by decide) (cost_positive W)
  exact Int.le_trans (Int.ofNat_le.mpr (Nat.div_le_div_left (ordering hW).2.1 hp))
    (event_bound s hW ha n)

theorem signed (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((n/cost W : Nat) : Int)+liveDelta s W a n ≤
        drift s a n+2*missCount s W a n ∧
      ((n/cost W : Nat) : Int)+drift s a n ≤
        liveDelta s W a n+2*evictionCount s W a n := by
  have hb := event_bound s hW ha n
  have hh := Lexicon.flux s hW a n
  omega

theorem accounted (f : FiniteState) (hf : f.black.Nodup) (hW : 0<W)
    (ha : W≤a) (n : Nat) :
    ((f.run a).black.length : Int) + liveDelta f.toState W a n +
      (n/cost W : Nat) - 2*missCount f.toState W a n ≤
      ((f.run (a+n)).black.length : Int) := by
  have hb := black_cache_balance f hf hW a n
  have ht := event_bound f.toState hW ha n
  unfold liveDelta
  omega

theorem finite (s : State) (hs : FiniteSupport s.board) (hW : 0<W)
    (ha : W≤a) (n : Nat) (A B : List Point)
    (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ (run s a).board p=true)
    (eB : ∀ p, p∈B ↔ (run s (a+n)).board p=true) :
    (A.length : Int) + liveDelta s W a n + (n/cost W : Nat) -
      2*missCount s W a n ≤ (B.length : Int) := by
  obtain ⟨f,hf,rfl⟩ := finiteSupport_representation s hs
  have ht := accounted f hf hW ha n
  rwa [finite_run_card_eq f hf a A hA eA,finite_run_card_eq f hf (a+n) B hB eB] at ht

theorem finite_prefix (s : State) (hs : FiniteSupport s.board) (hW : 0<W)
    (hN : W≤N) (A B : List Point) (hA : A.Nodup) (hB : B.Nodup)
    (eA : ∀ p, p∈A ↔ (run s W).board p=true)
    (eB : ∀ p, p∈B ↔ (run s N).board p=true) :
    (A.length : Int) - W + ((N-W)/cost W : Nat) -
      2*missCount s W W (N-W) ≤ (B.length : Int) := by
  have he : ∀ p, p∈B ↔ (run s (W+(N-W))).board p=true := by
    rwa [Nat.add_sub_of_le hN]
  have ht := finite s hs hW (Nat.le_refl W) (N-W) A B hA hB eA he
  have := cacheLive_length_le s W W
  unfold liveDelta at ht
  omega

end LangtonsAnt.BlackCountBound.Sluice.TwoWay
