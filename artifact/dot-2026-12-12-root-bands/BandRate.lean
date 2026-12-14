import BandTotal

/-!
# Uniform envelope with a four-site exponent

The total on the patch is at most 144·(2K+1) times 2^floor((m−1)/4).
For m congruent to 1 or 2 modulo four, 112 suffices.
-/

namespace LangtonsAnt.RangePower.Root.Cone.Bands
open Patch (Guard)
open Mouth (tally)
noncomputable section

def scale (m : Nat) := if ((m-1)/2)%2=0 then 112 else 144

variable {A : List Point} {s : State} {h n K m : Nat}

theorem scale_le (m : Nat) : scale m ≤ 144 := by unfold scale;split <;> omega

theorem tariff_rate (m : Nat) :
    32*factor m + 48*2^((m-1)/4) ≤ scale m * 2^((m-1)/4) := by
  have hb := factor_upper m
  unfold scale
  split
  · rename_i he
    unfold factor tariff
    rw [he]
    have := Nat.pow_pos (n:=(m-1)/4) (show 0<2 by decide)
    omega
  · omega

theorem uniform (g : Guard s n A K) :
    tally (fun p => p∈A) s n ≤ scale A.length * cap K ((A.length-1)/4) := by
  have hf := tariff_rate A.length
  have hu := Nat.mul_le_mul_left (2*K+1) hf
  rw [Nat.mul_left_comm (2*K+1) (scale _)] at hu
  unfold cap
  apply Nat.le_trans _ hu
  by_cases hm : 13≤A.length
  · have ht := offset g hm
    have he := Nat.le_mul_of_pos_left (16*(A.length+8)) (by omega : 0<2*K+1)
    omega
  · have ht := flat g 0
    rw [load_zero,threshold,show width A.length 0=A.length by simp [width],
      Nat.mul_add,Nat.mul_one] at ht
    have hw := Nat.mul_le_mul_right (2*((2*K+1)*factor A.length))
      (show A.length≤12 by omega)
    have hp : 0 < (2*K+1)*2^((A.length-1)/4) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    rw [Nat.mul_add (2*K+1) (32*_),Nat.mul_left_comm (2*K+1) 32,
      Nat.mul_left_comm (2*K+1) 48]
    omega

theorem ceiling (g : Guard s n A K) :
    tally (fun p => p∈A) s n ≤ 144 * cap K ((A.length-1)/4) :=
  Nat.le_trans (uniform g) (Nat.mul_le_mul_right _ (scale_le _))

theorem bits (hm : 0<m) (hv : n≤scale m * 2^((m-1)/4)) :
    4*n.log2 ≤ m+25 := by
  by_cases he : n=0
  · simp [he]
  let c := (m-1)/4
  have hh : 0<2^c := Nat.pow_pos (by decide)
  by_cases ha : ((m-1)/2)%2=0
  · have hs : scale m=112 := by simp [scale,ha]
    rw [hs] at hv
    have ht : n < 2^(c+7) := by rw [Nat.pow_add];change n<2^c*128;unfold c at *;omega
    have hq := (Nat.log2_lt he).mpr ht
    unfold c at hq
    omega
  · have ht : n < 2^(c+8) := by
      rw [Nat.pow_add]
      change n<2^c*256
      have hz := Nat.mul_le_mul_right (2^c) (scale_le m)
      unfold c at *
      omega
    have hq := (Nat.log2_lt he).mpr ht
    unfold c at hq
    omega

end
end LangtonsAnt.RangePower.Root.Cone.Bands
