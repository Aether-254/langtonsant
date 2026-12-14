import MoatCover

/-!
# Uniform positive lower support fractions outside separated channels
-/

namespace LangtonsAnt.Picket
open Mouth.Pocket.Ten (trace rangeSize range_grows range_mono)
open Mouth.Pocket.Ten.Track (seen seen_mem seen_nodup)
open Bent (exterior)

variable {S : Point → Prop} {s : State} {n r d : Nat}

/-- All initially black queried sites, independent of the tested region. -/
def ink (s : State) (n : Nat) := (seen (trace s) n).filter s.board

theorem ink_le {seed : List Point} (hs : ∀ p, s.board p=true → p∈seed) (n : Nat) :
    (ink s n).length≤seed.length := by
  have hd : (ink s n).Nodup := (seen_nodup _ _).sublist List.filter_sublist
  apply hd.length_le_of_subset
  intro p hp
  exact hs p (List.mem_filter.mp hp).2

open scoped Classical in
theorem local_bound (s : State) (n : Nat) (h : Admissible S) :
    rangeSize s n ≤ 861*(exterior S s n).length+817*((ink s n).length+1) := by
  apply range_cover h
  · intro i hit he
    exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,hit,rfl⟩,decide_eq_true he⟩
  · intro i hit hb
    exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,hit,rfl⟩,hb⟩

private theorem absorb {T K C : Nat} (hr : 861*r<d)
    (ht : 861*(r*C)+C≤T) (hb : T≤861*K+C) : r*T≤d*K := by
  have h₀ : r*C≤K := by omega
  calc
    _ ≤ r*(861*K+C) := Nat.mul_le_mul_left _ hb
    _ = 861*r*K+r*C := by rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm r 861]
    _ ≤ 861*r*K+K := Nat.add_le_add_left h₀ _
    _ = (861*r+1)*K := by rw [Nat.succ_mul (861*r)]
    _ ≤ _ := Nat.mul_le_mul_right _ hr

theorem robust_density (s : State) (hr : 861*r<d) :
    ∃ N, ∀ n≥N, ∀ S, Admissible S →
      r*rangeSize s n ≤ d*((exterior S s n).length+(ink s n).length) := by
  obtain ⟨N,hN⟩ := range_grows s (861*(r*817)+817)
  refine ⟨N,?_⟩
  intro n hn S h
  apply absorb hr (Nat.le_trans hN (range_mono s hn))
  apply Nat.le_trans (local_bound s n h)
  rw [Nat.mul_add 861,Nat.mul_succ 817,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (by decide : 817≤861)) _) _

theorem support_density (hf : FiniteSupport s.board) (hr : 861*r<d) :
    ∃ N, ∀ n≥N, ∀ S, Admissible S → r*rangeSize s n ≤ d*(exterior S s n).length := by
  obtain ⟨seed,hs⟩ := hf
  let C := 817*(seed.length+1)
  obtain ⟨N,hN⟩ := range_grows s (861*(r*C)+C)
  refine ⟨N,?_⟩
  intro n hn S h
  apply absorb hr (Nat.le_trans hN (range_mono s hn))
  exact Nat.le_trans (local_bound s n h)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 817 (Nat.succ_le_succ (ink_le hs n))) _)

theorem divergence (hf : FiniteSupport s.board) (K : Nat) :
    ∃ N, ∀ n≥N, ∀ S, Admissible S → K<(exterior S s n).length := by
  obtain ⟨seed,hs⟩ := hf
  obtain ⟨N,hN⟩ := range_grows s (861*K+817*(seed.length+1)+1)
  refine ⟨N,?_⟩
  intro n hn S h
  have := Nat.le_trans hN (range_mono s hn)
  have := local_bound s n h
  have := ink_le hs n
  omega

end LangtonsAnt.Picket
