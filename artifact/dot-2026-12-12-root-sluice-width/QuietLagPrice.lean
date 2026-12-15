import QuietWidthLaw

/-!
# Optimal denominators for the residue shift and paired streams

M is the black miss counter on [a,a+n). For paired estimates
count evictions over [a+r,a+r+n); for trimmed estimates on the
original window retain only n−r terms of the quotient numerator.
For both conventions the least positive denominator is Q(V)+1.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Width
open Exact (Q)
open Lexicon (mark)
open Lag (round paired)

def Shifted (W d : Nat) :=
  ∀ s : State, ∀ a, round W≤a → ∀ n,
    (((n-W%4)/d : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n

def Paired (W d : Nat) :=
  ∀ s : State, ∀ a, round W≤a → ∀ n,
    ((n/d : Nat) : Int) ≤ paired s W a n

variable {s : State} {W a d n : Nat}

theorem pair_bound (hW : 0<W) (hd : Exact.price (round W)≤d) : Paired W d := by
  intro s a ha n
  by_cases hv : 0<round W
  · rw [Lag.pair_pos hv ha,Lexicon.events]
    exact Exact.sufficient hv hd s a ha n
  rw [Lag.pair_zero hW (by omega)]
  exact Int.ofNat_le.mpr (Nat.div_le_self _ _)

theorem weaken (h : Paired W d) : Shifted W d :=
  fun s a ha n => Int.le_trans (h s a ha (n-W%4)) (Lag.trim s W a n)

theorem necessary (hW : 0<W) (hd : 0<d) (h : Shifted W d) :
    Exact.price (round W)≤d := by
  have hv := Lag.clip W
  obtain ⟨f,_,_,_,_,_,_,hz,_⟩ := Exact.witness hW
  have ht := h f.toState W (by omega) (Q W)
  rw [←Lexicon.events,hz,law W,Nat.add_sub_cancel] at ht
  have hh : Q (round W)/d < 1 := by omega
  have hm := (Nat.div_lt_iff_lt_mul hd).mp hh
  rw [Nat.one_mul] at hm
  exact hm

theorem shifted_optimal (hW : 0<W) (hd : 0<d) :
    Shifted W d ↔ Exact.price (round W)≤d :=
  ⟨necessary hW hd,fun h => weaken (pair_bound hW h)⟩

theorem paired_optimal (hW : 0<W) (hd : 0<d) :
    Paired W d ↔ Exact.price (round W)≤d :=
  ⟨fun h => necessary hW hd (weaken h),pair_bound hW⟩

theorem same_window (s : State) (hW : 0<W) (ha : round W≤a) (n : Nat) :
    (((n-W%4)/Exact.price (round W) : Nat) : Int) ≤
      missCount s W a n+evictionCount s W a n :=
  weaken (pair_bound hW (Nat.le_refl _)) s a ha n

theorem slide {A B u v n : Nat} (hv : u≤v) (he : A+u=B+v) (hp : 0<B) :
    (n-u)/A ≤ (n-v)/B := by
  by_cases h : n-u<A
  · rw [Nat.div_eq_of_lt h]
    exact Nat.zero_le _
  have hm := Nat.div_mul_le_self (n-u) A
  have hh : 1≤(n-u)/A :=
    (Nat.le_div_iff_mul_le (by omega : 0<A)).mpr (by rw [Nat.one_mul];omega)
  have hi : v-u ≤ (n-u)/A*(v-u) :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hh)
  have hd : (n-u)/A*A=(n-u)/A*(B+(v-u)) :=
    congrArg (fun q => (n-u)/A*q) (by omega : A=B+(v-u))
  rw [hd,Nat.mul_add] at hm
  apply (Nat.le_div_iff_mul_le hp).mpr
  omega

theorem unshifted (s : State) (hW : 0<W) (ha : round W≤a) (n : Nat) :
    ((n/Exact.price W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  Int.le_trans (Int.ofNat_le.mpr
    (slide (n:=n) (Nat.zero_le _) (price W) (Nat.succ_pos _))) (same_window s hW ha n)

end LangtonsAnt.BlackCountBound.Sluice.Width
