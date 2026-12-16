import BasinSpliceCensus

/-! The physical period is already forced by the first-visit signal. -/
namespace LangtonsAnt.Basin.Splice
open Ripple.Fibre Spray

variable {m n Q K T : Nat} {w : Point}

theorem pair (hm : 2≤m) (hn : 4≤n) :
    (¬Fresh (seed m) n ∧ ¬Fresh (seed m) (n+1)) ↔ n%period m=3 := by
  have hp : 6<period m := by unfold period;omega
  rw [(signals hm n).1,(signals hm (n+1)).1]
  by_cases he : n%period m=3
  · rw [Nat.add_mod,he,Nat.mod_eq_of_lt (show 1<period m by omega),
      Nat.mod_eq_of_lt (show 3+1<period m by omega)]
    omega
  by_cases hg : n%period m=4
  · rw [Nat.add_mod,hg,Nat.mod_eq_of_lt (show 1<period m by omega),
      Nat.mod_eq_of_lt (show 4+1<period m by omega)]
    omega
  omega

theorem primitive (hm : 2≤m) : Beat (seed m) Q ↔ period m∣Q := by
  constructor
  · rintro ⟨N,hN⟩
    let t := period m*(N+1)+3
    have hp : 6<period m := by unfold period;omega
    have ht : 4≤t ∧ N≤t := by
      have := Nat.le_mul_of_pos_left (N+1) (show 0<period m by omega)
      unfold t;omega
    have hi : t%period m=3 := by
      unfold t
      rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    have hh : (t+Q)%period m=3 := by
      rw [←pair hm (by omega),show t+Q+1=t+1+Q by omega,hN t ht.2,hN _ (by omega)]
      exact (pair hm ht.1).mpr hi
    have h₀ : period m ∣ t-3 := ⟨N+1,by unfold t;omega⟩
    have h₁ : period m ∣ t+Q-3 := by
      have := Nat.mod_add_div (t+Q) (period m)
      exact ⟨(t+Q)/period m,by omega⟩
    have hx := Nat.dvd_sub h₁ h₀
    rwa [show t+Q-3-(t-3)=Q by omega] at hx
  · rintro ⟨k,rfl⟩
    exact ((gain hm).multiply k).beat

theorem range_iff (hm : 2≤m) : Grows (volume (seed m)) Q K ↔
    ∃ k, Q=period m*k ∧ K=(2*m+2)*k := by
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := (primitive hm).mp h.beat
    refine ⟨k,rfl,?_⟩
    obtain ⟨N,hN⟩ := h
    obtain ⟨A,hA⟩ := (gain hm).multiply k
    exact Nat.add_left_cancel ((hN (N+A) (by omega)).symm.trans (hA _ (by omega)))
  · rintro ⟨k,rfl,rfl⟩;exact (gain hm).multiply k

theorem divides (hm : 2≤m) (h : HighwayFrom (seed m) T Q w) (hq : 0<Q) : period m∣Q :=
  (primitive hm).mp ((occupied h hq).mpr rfl).beat

theorem minimal (hm : 2≤m) : Ford.Minimal (seed m) (period m) :=
  fun hq h => Nat.le_of_dvd hq (divides hm h hq)

end LangtonsAnt.Basin.Splice
