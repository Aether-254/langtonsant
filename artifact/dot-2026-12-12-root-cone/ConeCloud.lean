import ConePrice

/-!
# Connected clouds with a common affine guarantee

The peak pays the same tariff for every stage, with no compounding
along the chain. Even the zero-rim case is available.
-/

namespace LangtonsAnt.RangePower.Root.Cone
open Patch (Guard Rim Cluster distance)
noncomputable section

variable {m K n : Nat} {A : List Point} {p : Point} {s : State}

theorem factor_pos (m : Nat) : 0 < factor m := by
  unfold factor tariff
  omega

theorem factor_upper (m : Nat) : factor m ≤ 3*2^((m-1)/4) := by
  let c := (m-1)/4
  have hh : 0<2^c := Nat.pow_pos (by decide)
  change tariff c _ ≤ 3*2^c
  unfold tariff
  rcases show ((m-1)/2)%2=0 ∨ ((m-1)/2)%2=1 by omega with h | h <;>
    rw [h,Nat.pow_succ] <;> omega

theorem self_le (m k : Nat) : k ≤ threshold m k := by
  have := Nat.le_mul_of_pos_right (2*k+1) (factor_pos m)
  unfold threshold
  omega

theorem enlarged (g : Guard s n A K) (hp : p∈A) :
    visits s n p ≤ 1+6*((2*K+1)*2^((A.length-1)/4)) := by
  have he := bound g hp
  have hh := Nat.mul_le_mul_left (2*K+1) (factor_upper A.length)
  rw [Nat.mul_left_comm (2*K+1) 3] at hh
  unfold threshold at he
  omega

theorem boundary (hp : p∈A) (hm : A.length≤m)
    (hv : threshold m K < visits s n p) :
    ∃ q, Rim A q ∧ K < visits s n q ∧ visits s n p ≤ threshold m (visits s n q) := by
  suffices aux : ∀ j L : Nat, visits s n p ≤ L+j → threshold m L < visits s n p →
      ∃ q, Rim A q ∧ L < visits s n q ∧ visits s n p ≤ threshold m (visits s n q) from
    aux (visits s n p) K (by omega) hv
  intro j
  induction j with
  | zero =>
    intro L he hh
    have := self_le m L
    omega
  | succ j ih =>
    intro L he hh
    have hs : ∃ q, Rim A q ∧ L < visits s n q := by
      apply Classical.byContradiction
      intro hc
      have hg : Guard s n A L := fun q hq => Nat.le_of_not_gt (fun ht => hc ⟨q,hq,ht⟩)
      exact Nat.not_lt_of_ge (bound_le hg hp hm) hh
    obtain ⟨q,hq,hl⟩ := hs
    by_cases hr : visits s n p ≤ threshold m (visits s n q)
    · exact ⟨q,hq,hl,hr⟩
    obtain ⟨r,hm',hh',hu⟩ := ih (visits s n q) (by omega) (Nat.lt_of_not_ge hr)
    exact ⟨r,hm',Nat.lt_trans hl hh',hu⟩

theorem cloud (hv : threshold m K < visits s n p) :
    ∃ A : List Point, Cluster p A ∧ A.Nodup ∧ A.length=m+1 ∧
      ∀ q∈A, distance p q ≤ m ∧ K < visits s n q ∧
        visits s n p ≤ threshold m (visits s n q) := by
  suffices aux : ∀ i ≤ m, ∃ A : List Point, Cluster p A ∧ A.length=i+1 ∧
      ∀ q∈A, K < visits s n q ∧ visits s n p ≤ threshold m (visits s n q) by
    obtain ⟨B,hB,hl,hb⟩ := aux m (Nat.le_refl _)
    exact ⟨B,hB,hB.nodup,hl,fun q hq => ⟨by have := hB.radius hq;omega,hb q hq⟩⟩
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨[p],.root,rfl,?_⟩
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact ⟨Nat.lt_of_le_of_lt (self_le _ _) hv,self_le _ _⟩
  | succ i ih =>
    intro hi
    obtain ⟨B,hB,hl,hb⟩ := ih (by omega)
    obtain ⟨q,hq,hk,hu⟩ := boundary hB.mem (by omega) hv
    refine ⟨q::B,.grow hB hq,by rw [List.length_cons,hl],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hk,hu⟩
    · exact hb z hz

theorem twelve (g : Guard s n A K) (hp : p∈A) (hm : A.length≤12) :
    visits s n p ≤ 40*K+21 := by
  have he := bound_le g hp hm
  rw [threshold,show factor 12=10 by decide] at he
  omega

theorem thirteen_hot (hv : 40*K+21 < visits s n p) :
    ∃ A : List Point, Cluster p A ∧ A.Nodup ∧ A.length=13 ∧
      ∀ q∈A, distance p q ≤ 12 ∧ K < visits s n q ∧
        visits s n p ≤ 40*visits s n q+21 := by
  obtain ⟨B,hB,hN,hl,hb⟩ := cloud (show threshold 12 K < visits s n p by
    rw [threshold,show factor 12=10 by decide];omega)
  refine ⟨B,hB,hN,hl,?_⟩
  intro q hq
  obtain ⟨hd,hv',hu⟩ := hb q hq
  rw [threshold,show factor 12=10 by decide] at hu
  exact ⟨hd,hv',by omega⟩

end
end LangtonsAnt.RangePower.Root.Cone
