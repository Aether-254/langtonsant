import QuietBill

/-!
# Interpolating between exact pairing and same-window pricing

Pay for an eviction delay p≤r, r=W mod 4, by discarding r−p
transitions to recover the fully paired window. Apply the sharp
startup estimate before shifting the remaining numerator.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Skew
open Start (peak)
open Lexicon (mark)
open Exact (price)
open Lag (round paired)

variable {W a n p h c d B : Nat}

theorem full (hp : 0<round W) (s : State) (a n : Nat) :
    paired s W a n=(mark s (round W) a n : Int) := by
  have hh := aligned hp (Lag.clip W).1 (Nat.mod_lt W (by decide : 0<4)) s a n
  rwa [(Lag.clip W).2] at hh

theorem loss (hW : 0<W) (hp : p≤W%4) (s : State) (a n : Nat) :
    paired s W a (n-(W%4-p)) ≤ bill s W a n p := by
  by_cases hu : p<W
  · rw [reduce hp hu,Lexicon.events]
    have ht := Lag.trim s (W-p) a n
    have he : (W-p)%4=W%4-p := by omega
    have hr : round (W-p)=round W := by unfold round;omega
    rw [he] at ht
    by_cases hv : 0<round W
    · rw [full hv]
      rwa [full (by omega : 0<round (W-p)),hr] at ht
    rw [Lag.pair_zero hW (by omega)]
    rwa [Lag.pair_zero (by omega : 0<W-p) (by omega)] at ht
  rw [show p=W by omega,small hW (by omega),
    Lag.pair_zero hW (by unfold round;omega),show W%4-W=0 by omega,Nat.sub_zero]
  exact Int.le_refl _

theorem invoice (hW : 0<W) (hb : price (round W)≤B) (hc : c+peak (round W) a<B)
    (s : State) (n : Nat) :
    (((n+c)/B : Nat) : Int) ≤ paired s W a n := by
  by_cases hv : 0<round W
  · rw [full hv,Lexicon.events]
    exact Start.sufficient hv hb hc s n
  rw [Lag.pair_zero hW (by omega)]
  apply Int.ofNat_le.mpr
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<B)).mpr
  have hm := Nat.mul_le_mul_left n (by omega : 1≤B)
  rw [Nat.mul_one] at hm
  rw [Nat.succ_mul]
  omega

theorem quotient (hh : p+h≤W%4) (he : d+h=B+(W%4-p)) (hb : 0<B) (n c : Nat) :
    (n+c-h)/d ≤ (n-(W%4-p)+c)/B := by
  apply Nat.le_trans (Width.slide (n:=n+c) (by omega : h≤W%4-p) he hb)
  exact Nat.div_le_div_right (by omega : n+c-(W%4-p)≤n-(W%4-p)+c)

theorem sufficient (hW : 0<W) (hh : p+h≤W%4)
    (hd : price W≤d+p+h) (hc : c+peak W a<d+p+h) (s : State) (n : Nat) :
    (((n+c-h)/d : Nat) : Int) ≤ bill s W a n p := by
  let B := d+h-(W%4-p)
  rw [Width.price W] at hd
  rw [rounded W a] at hc
  have hp : 0<price (round W) := Nat.succ_pos _
  have hb : price (round W)≤B := by unfold B;omega
  have he : d+h=B+(W%4-p) := by unfold B;omega
  apply Int.le_trans _ (loss hW (by omega : p≤W%4) s a n)
  apply Int.le_trans _ (invoice hW hb (by unfold B;omega : c+peak (round W) a<B) s _)
  exact Int.ofNat_le.mpr (quotient hh he (by omega) n c)

end LangtonsAnt.BlackCountBound.Sluice.Skew
