import WickerPool

/-!
# The certificate budget is eventually smaller than the payload space

A single explicit positive payload length is enough. The large
length is used symbolically, never enumerated.
-/
namespace LangtonsAnt.Pigment.Wicker
set_option maxHeartbeats 500000

def reach (c : Nat) := (c*(465^2*65536)+1)*3

theorem capacity (c : Nat) (r : Nat) (u : c*(465^2*65536)<r) :
    c*((144*(r*3)+32+1)^2*65536)<2^(r*3) := by
  have p : 0<r := by omega
  have h : 144*(r*3)+32+1≤465*r := by omega
  calc
    _ ≤ c*((465*r)^2*65536) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))
    _ = (c*(465^2*65536))*r^2 := by rw [Nat.mul_pow];ac_rfl
    _ < r*r^2 := Nat.mul_lt_mul_of_pos_right u (Nat.pow_pos p)
    _ = r^3 := by rw [Nat.mul_comm r,←Nat.pow_succ]
    _ < (2^r)^3 := Nat.pow_lt_pow_left (Nat.lt_pow_self (by decide : 1<2)) (by decide)
    _ = _ := (Nat.pow_mul ..).symm

theorem too_many (c : Nat) :
    0<reach c ∧ c*((144*reach c+32+1)^2*65536)<2^reach c :=
  ⟨by unfold reach;omega,capacity c _ (Nat.lt_succ_self _)⟩

#print axioms capacity
#print axioms too_many
end LangtonsAnt.Pigment.Wicker
