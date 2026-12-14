import MeshGap

/-!
# A polynomial deadline sensitive to the maximal wall gap

With a support cover the estimate works without a numerical restriction
on the gap. Up to gap 11 the support term can be eliminated using the
local projection estimate. The two coordinates are counted separately.
-/

namespace LangtonsAnt.Picket.Mesh
open Mouth.Pocket.Ten (rangeSize)
open Time (Covers tally_rotation seen_cover)

noncomputable section

variable {s : State} {n m T K M : Nat} {D : Int → Prop} {xs : List Point}

def charge (m T K : Nat) : Nat :=
  (30*T+27)*(if m=0 then K+1 else (4*T+1)^m*(K+(4*T+1)))

theorem time_cover (hc : Covers s n xs) (h : Spaced D (5+2*m)) :
    n < charge m xs.length (visits Prod.fst D s n) := by
  unfold charge
  split
  · rename_i he
    subst m
    exact blocks hc h
  · have hh := propagate hc D m
    have ht := blocks hc h.halo
    exact Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_left _ (by omega))

theorem mixed (s : State) (n : Nat) (h : Spaced D (5+2*m)) :
    n < charge m (rangeSize s n) (visits Prod.fst D s n) ∧
    n < charge m (rangeSize s n) (visits Prod.snd D s n) := by
  have hc := seen_cover s n
  refine ⟨time_cover hc h,?_⟩
  have hh := time_cover (hc.rotate .east) h
  rw [List.length_map] at hh
  unfold visits at hh
  rw [tally_rotation] at hh
  exact hh

theorem charge_mono {T' K' : Nat} (ht : T≤T') (hk : K≤K') :
    charge m T K≤charge m T' K' := by
  unfold charge
  apply Nat.mul_le_mul (by omega)
  split
  · omega
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)

def deadline (m K M : Nat) := charge m (861*K+817*(M+1)) K

theorem deadline_mono {K' M' : Nat} (hk : K≤K') (hm : M≤M') :
    deadline m K M ≤ deadline m K' M' := charge_mono (by omega) hk

theorem paid (s : State) (n : Nat) (h : Spaced D (5+2*m)) (hm : m≤3) :
    n < deadline m (visits Prod.fst D s n) (ink s n).length ∧
    n < deadline m (visits Prod.snd D s n) (ink s n).length := by
  have ⟨hx,hy⟩ := site_bound s n (h.mono (by omega))
  have h₁ := Nat.le_trans hx (Nat.add_le_add_right
    (Nat.mul_le_mul_left 861 (sites_le Prod.fst D s n)) _)
  have h₂ := Nat.le_trans hy (Nat.add_le_add_right
    (Nat.mul_le_mul_left 861 (sites_le Prod.snd D s n)) _)
  have ⟨ht,hu⟩ := mixed s n h
  exact ⟨Nat.lt_of_lt_of_le ht (charge_mono h₁ (Nat.le_refl _)),
    Nat.lt_of_lt_of_le hu (charge_mono h₂ (Nat.le_refl _))⟩

/-- One deadline works simultaneously on both axes for every wall set
with the specified gap, including sets selected after seeing the prefix. -/
theorem force {seed : List Point} (hs : ∀ p, s.board p=true → p∈seed)
    (hm : m≤3) (hn : deadline m K seed.length≤n) :
    ∀ D, Spaced D (5+2*m) →
      K<visits Prod.fst D s n ∧ K<visits Prod.snd D s n := by
  intro D h
  have ⟨hx,hy⟩ := paid s n h hm
  have hi := ink_le hs n
  constructor
  · exact Nat.lt_of_not_ge (fun hc => Nat.not_lt_of_ge (Nat.le_trans (deadline_mono hc hi) hn) hx)
  · exact Nat.lt_of_not_ge (fun hc => Nat.not_lt_of_ge (Nat.le_trans (deadline_mono hc hi) hn) hy)

end
end LangtonsAnt.Picket.Mesh
