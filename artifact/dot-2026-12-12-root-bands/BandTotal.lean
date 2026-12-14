import BandMass

/-!
# Closed-form total occupation without a linear prefactor

Stop at width 13–16. At that point direct multiplication of the global
pointwise threshold costs only a constant number of copies. Before the
stop, the reserve pays for four tickets per layer.
-/

namespace LangtonsAnt.RangePower.Root.Cone.Bands
open Patch (Guard)
open Mouth (tally)
noncomputable section

def bill (m : Nat) :=
  if 13≤m then
    min (2*m*factor m) (32*factor m + 48*2^((m-1)/4) - 16*(m+8))
  else 2*m*factor m

variable {A : List Point} {s : State} {h n K m : Nat}

private theorem short_reserve (K : Nat) (hw : 13≤width m h) (hu : width m h≤16) :
    reserve m K h ≤ 48*cap K ((m-1)/4) := by
  have hf : (m-1)/4=h+1+1+1 := by unfold width at *;omega
  have hh := Nat.mul_le_mul_right (cap K h) (show width m h+8≤24 by omega)
  unfold reserve
  rw [hf,cap_double,cap_double,cap_double]
  omega

theorem layers (g : Guard s n A K) (hw : 13≤width A.length h) :
    load A s n K h + reserve A.length K h ≤
      width A.length h + 16*(threshold A.length K-1) + 48*cap K ((A.length-1)/4) := by
  induction hr : width A.length h using Nat.strongRecOn generalizing h with
  | ind r ih =>
    by_cases hu : r≤16
    · have ht := flat g h
      have hh := short_reserve K hw (by omega)
      have he := Nat.mul_le_mul_right (threshold A.length K - 1) hu
      rw [Nat.mul_sub,Nat.mul_one] at he
      rw [hr] at ht
      omega
    · have hv : width A.length h = width A.length (h+1)+4 := by
        unfold width at *;omega
      have hi := ih (width A.length (h+1)) (by omega) (h:=h+1) (by omega) rfl
      have hf := four g (h:=h) (by omega)
      have ht := rolling (h:=h) (m:=A.length) (by omega) K
      omega

theorem offset (g : Guard s n A K) (hm : 13≤A.length) :
    tally (fun p => p∈A) s n + (2*K+1)*(16*(A.length+8)) ≤
      A.length + (2*K+1)*(32*factor A.length + 48*2^((A.length-1)/4)) := by
  have ht := layers g (h:=0) (by simpa [width] using hm)
  rw [load_zero,reserve,threshold] at ht
  simp only [width,cap,Nat.mul_zero,Nat.pow_zero,Nat.mul_one,Nat.sub_zero,
    Nat.add_sub_cancel_left] at ht
  rw [show (2*K+1)*(16*(A.length+8))=16*((A.length+8)*(2*K+1)) by ac_rfl,
    Nat.mul_add (2*K+1) (32*_),Nat.mul_left_comm (2*K+1) 32,
    Nat.mul_left_comm (2*K+1) 48]
  omega

theorem whole (g : Guard s n A K) :
    tally (fun p => p∈A) s n ≤ A.length + (2*K+1)*bill A.length := by
  have hf := flat g 0
  rw [load_zero,threshold,show width A.length 0=A.length by simp [width],
    Nat.mul_add,Nat.mul_one] at hf
  rw [show A.length*(2*((2*K+1)*factor A.length))=
    (2*K+1)*(2*A.length*factor A.length) by ac_rfl] at hf
  unfold bill
  split
  · rename_i hm
    have hh := offset g hm
    by_cases he : 2*A.length*factor A.length ≤
        32*factor A.length + 48*2^((A.length-1)/4) - 16*(A.length+8)
    · rw [Nat.min_eq_left he];exact hf
    · rw [Nat.min_eq_right (Nat.le_of_not_ge he),Nat.mul_sub]
      omega
  · exact hf

theorem bill_limit (m : Nat) : bill m ≤ 144*2^((m-1)/4) := by
  have hh := factor_upper m
  unfold bill
  split
  · omega
  · rename_i hm
    have := Nat.mul_le_mul_right (factor m) (show 2*m≤24 by omega)
    omega

theorem coarse (g : Guard s n A K) :
    tally (fun p => p∈A) s n ≤ A.length + 144*cap K ((A.length-1)/4) := by
  have he := Nat.mul_le_mul_left (2*K+1) (bill_limit A.length)
  rw [Nat.mul_left_comm (2*K+1) 144] at he
  exact Nat.le_trans (whole g) (Nat.add_le_add_left he _)

end
end LangtonsAnt.RangePower.Root.Cone.Bands
