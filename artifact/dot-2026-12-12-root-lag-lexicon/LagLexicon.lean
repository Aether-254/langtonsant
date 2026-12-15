import LagPrefix

/-!
# Effective memory width for black-event bounds

W=V+r with V a multiple of four and 0≤r<4. All transition
windows below are half-open. The full quotient for signed
growth and C2 only uses the original-width black miss counter.
For a sum over the same interval of black misses and black
evictions one may take the better of two bounds.
-/

namespace LangtonsAnt.BlackCountBound.Lag
open Lexicon (count geometric drift liveDelta)

variable {s : State} {W a n : Nat}

theorem effective (s : State) (hW : 0<W) (ha : W≤a) (n : Nat) :
    ((max (n/count W) ((n-W%4)/count (round W)) : Nat) : Int) ≤
      missCount s W a n + evictionCount s W a n := by
  have h₀ := Lexicon.event_bound s hW ha n
  have h₁ := same_window s hW (Nat.le_trans (Nat.sub_le _ _) ha) n
  omega

theorem same_geometric (s : State) (hW : 0<W) (ha : round W≤a) (n : Nat) :
    (((n-W%4)/geometric (round W) : Nat) : Int) ≤
      missCount s W a n + evictionCount s W a n :=
  Int.le_trans (Int.ofNat_le.mpr (Nat.div_le_div_left
    (Lexicon.priced _) (Lexicon.positive s _))) (same_window s hW ha n)

theorem short_sum (s : State) (hW : 0<W) (hu : W<4) (a n : Nat) :
    ((n-W : Nat) : Int) ≤ missCount s W a n + evictionCount s W a n := by
  have hz : round W=0 := by unfold round;omega
  have ht := trim s W a n
  rwa [pair_zero hW hz,Nat.mod_eq_of_lt hu] at ht

theorem seven (s : State) (ha : 4≤a) (n : Nat) :
    (((n-3)/16 : Nat) : Int) ≤ missCount s 7 a n + evictionCount s 7 a n := by
  have ht := same_window s (by decide : 0<7) ha n
  exact Int.le_trans (Int.ofNat_le.mpr
    (Nat.div_le_div_left (Lexicon.binary 4) (Lexicon.positive s 4))) ht

theorem seven_growth (s : State) (ha : 4≤a) (n : Nat) :
    ((n/16 : Nat) : Int) + liveDelta s 4 a n ≤
      drift s a n + 2*missCount s 7 a n := by
  have ht := growth s (by decide : 0<7) ha n
  change ((n/count 4 : Nat) : Int) + liveDelta s 4 a n ≤ _ at ht
  have hu : n/16≤n/count 4 :=
    Nat.div_le_div_left (Lexicon.binary 4) (Lexicon.positive s 4)
  omega

end LangtonsAnt.BlackCountBound.Lag
