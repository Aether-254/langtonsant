import RateProfile

/-!
# Unit slope without a patch-sized radix

A missed eastern neighbor forces a complete vertical arm. The end of
that arm is a new witness with the *same* level but a smaller rank.
The Western estimate follows by reflection.
-/

namespace LangtonsAnt.RangePower.Surge.Rate
open Patch (Guard Adj)
noncomputable section

variable {s : State} {A : List Point} {K k M n i : Nat} {x y z : Int}

theorem east (g : Guard s n A K) (hk : 0<K)
    (h : i+1 ≤ skyline s n A K k M y x) : i ≤ skyline s n A K k M y (x+1) := by
  have hi : i ≤ M := Nat.le_trans (Nat.le_succ _) (Nat.le_trans h (sky_le _ _ _ _ _ _ _ _))
  apply Nat.le_of_not_gt
  intro he
  obtain ⟨w,hw,hm,hu⟩ := source (by omega) h
  suffices aux : ∀ b : Nat, ∀ z : Int, rank A k z ≤ b → y≤z → (x,z)∈A →
      cost A K k z (i+1) < visits s n (x,z) → False from
    aux _ _ (Nat.le_refl _) hw hm hu
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro z hb hz hp hv
    have hg := cost_ge A K k z i
    have ht := hv
    rw [cost_next] at ht
    have wall (j : Nat) (_ : j<2^k) (hh : (x,z+j)∈A) :
        visits s n (x+1,z+j) ≤ cost A K k z i := by
      apply Nat.le_of_not_gt
      intro hv'
      have hq := g.next hh (q:=(x+1,z+j)) (by simp only [Adj];omega)
        (Nat.lt_of_le_of_lt hg hv')
      exact Nat.not_lt_of_ge (start hi (by omega) hq
        (Nat.lt_of_le_of_lt (cost_down _ _ _ _ (by omega)) hv')) he
    obtain ⟨hall,hv'⟩ := upright g hp hg (by omega) (Nat.pow_pos (by decide)) ht wall
    have hc := consume hall
    have hs := cost_climb K (i+1) hall
    have hn := Int.natCast_nonneg (2^k)
    exact ih (rank A k (z+↑(2^k : Nat))) (by omega) _ (Nat.le_refl _) (by omega)
      (hall _ (Nat.le_refl _)) (by omega)

theorem west (g : Guard s n A K) (hk : 0<K)
    (h : i+1 ≤ skyline s n A K k M y x) : i ≤ skyline s n A K k M y (x-1) := by
  rw [←sky_flip] at h ⊢
  rw [show -(x-1) = -x+1 by omega]
  exact east g.reflect hk h

theorem slope (g : Guard s n A K) (hk : 0<K) (k M : Nat) (y x z : Int) :
    skyline s n A K k M y x ≤ skyline s n A K k M y z + (x-z).natAbs := by
  let u := skyline s n A K k M y
  suffices aux : ∀ d : Nat, ∀ p : Int, (p-z).natAbs ≤ d → u p ≤ u z + d from
    aux _ _ (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro p hp
    rw [show p=z by omega];omega
  | succ d ih =>
    intro p hp
    by_cases he : p=z
    · rw [he];omega
    by_cases hn : 0 < u p
    · have hi : u p - 1 + 1 ≤ u p := by omega
      by_cases hl : p<z
      · have hs : u p - 1 ≤ u (p+1) := east g hk hi
        have := ih (p+1) (by omega)
        omega
      · have hs : u p - 1 ≤ u (p-1) := west g hk hi
        have := ih (p-1) (by omega)
        omega
    · omega

end
end LangtonsAnt.RangePower.Surge.Rate
