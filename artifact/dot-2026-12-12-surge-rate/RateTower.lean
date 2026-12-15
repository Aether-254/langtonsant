import RateArc

/-!
# The discounted skyline pays the transfer budget

Charged drops occur at listed points even for a disconnected patch.
A witness at the first row of a strict upper half-plane therefore
pays only with that half-plane's entries.
-/

namespace LangtonsAnt.RangePower.Surge.Rate
open Patch (Guard)
noncomputable section

variable {s : State} {A : List Point} {K k M n H : Nat} {x y : Int}

def permit (g : Guard s n A K) (hk : 0<K) (k M H : Nat) (y : Int) :
    Permit (skyline s n A K k M y) (skyline s n A K k M (y+1))
      k (slack k) 4 (2^M) H where
  tax := tax _ _ M (slack k)
  down := down s n A K k M y
  slope := slope g hk k M (y+1)
  price := by
    intro j _ x
    exact price (sky_le _ _ _ _ _ _ _ _) _ _ _ _
  splitPay := by
    intro j hj l m a x hl hr hx he _ hh
    exact split_pay (run_right g hk k M y) (run_flip g hk k M y)
      (sky_le s n A K k M y) hj hl hr hx he hh

theorem tower (g : Guard s n A K) (hk : 0<K) (k M H : Nat) :
    Tower (skyline s n A K k M) A k (slack k) 4 (2^M) H where
  positive := Nat.pow_pos (by decide)
  permit := fun y => ⟨permit g hk k M H y⟩
  source := by
    intro y x hu
    obtain ⟨z,hz,hp,_⟩ := source hu (Nat.le_refl _)
    exact ⟨z,hz,hp⟩
  charge := fun _ _ h => (erased h).1

def weight (k : Nat) := allowance (slack k) 4 k

theorem weight_le (k : Nat) : weight k ≤ 2*k+11 := by
  unfold weight allowance slack;omega

theorem heavy (g : Guard s n A K) (hk : 0<K) (hp : (x,y)∈A)
    (hv : cost A K k y (H+span k) < visits s n (x,y)) :
    H*2^k ≤ weight k * (future A y).length :=
  (tower g hk k (H+span k) H).depth (start (Nat.le_refl _) (Int.le_refl _) hp hv)

end
end LangtonsAnt.RangePower.Surge.Rate
