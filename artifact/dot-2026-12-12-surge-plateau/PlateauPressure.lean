import PlateauTower

/-!
# A constant numerator in the local occupation exponent

Only the first step to the chosen side uses a patch-sized radix.
Subsequent levels use base k, with a rank correction counting groups
of 2^k sites on that side alone.
-/

namespace LangtonsAnt.RangePower.Surge.Plateau
open Patch (Guard)
open Profile (radix)
open Rate (cost base_pos)
noncomputable section

variable {A : List Point} {s : State} {n K : Nat} {p : Point}

def exponent (m k : Nat) := 16 * m / 2^k + 1 + span k

def factor (m k : Nat) := Rate.base k ^ exponent m k * 4^(m/2^k)

theorem half (g : Guard s n A K) (hk : 0<K) (hp : p∈A)
    {m : Nat} (hm : side A p ≤ m) (k : Nat) :
    visits s n p ≤ radix A.length * (factor m k * K) := by
  obtain ⟨x,y⟩ := p
  apply Nat.le_of_not_gt
  intro hv
  have hf : K ≤ factor m k * K := Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.pow_pos (base_pos _)) (Nat.pow_pos (by decide)))
  obtain ⟨q,_,hq,hh,_⟩ := g.right hp hf (by omega) hv
  have he : cost A K k (y+1) (exponent m k) ≤ factor m k * K := by
    rw [cost,factor,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hm)))
  have ht := heavy (H:=16*m/2^k+1) (k:=k) g hk hq (Nat.lt_of_le_of_lt he hh)
  have hu := Nat.le_trans ht (Nat.mul_le_mul_left _ hm)
  exact Nat.not_lt_of_ge hu (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.pow_pos (by decide)))

theorem pressure (g : Guard s n A K) (hk : 0<K) (hp : p∈A) (k : Nat) :
    visits s n p ≤ radix A.length * (factor ((A.length-1)/2) k * K) := by
  by_cases h : side A p ≤ (A.length-1)/2
  · exact half g hk hp h k
  obtain ⟨t,ht,he⟩ := Root.Cone.flipped g p
  have hr := separate hp
  have hm : side (A.map Root.Cone.flipY) (Root.Cone.flipY p) ≤ (A.length-1)/2 := by omega
  have hu := half ht hk (List.mem_map.mpr ⟨_,hp,rfl⟩) hm k
  rwa [List.length_map,he] at hu

theorem zero_or_positive (g : Guard s n A K) (hp : p∈A) (k : Nat) :
    visits s n p ≤ radix A.length * (factor ((A.length-1)/2) k * max 1 K) :=
  pressure (fun q h => Nat.le_trans (g q h) (Nat.le_max_right _ _)) (by omega) hp k

end
end LangtonsAnt.RangePower.Surge.Plateau
