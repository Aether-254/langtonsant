import FoldAlteredRace

/-!
# The physical shift can start between the list clocks

The finite-support altered seed has no positive translation
from time zero; its primitive law starts at time one. The first
successful normalized list is reached at time two. Thus the exact
list onset is not in general the least physical preperiod.
-/

namespace LangtonsAnt.FreshPieces.Fold.Sample

private theorem powers_of_shift {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (k : Nat) : HighwayFrom s T (P*k) (scalePoint v k) := by
  intro j hj
  induction k with
  | zero => simp [scalePoint]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    obtain ⟨hp,hd⟩ := h (j+P*k) (by omega)
    rw [hp,hd,ih.1,ih.2]
    simp only [scalePoint,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc,and_self]

theorem altered_shift : HighwayFrom (seed 102 altered) 1 104 (2,2) := by
  have h : HighwayFrom (seed 102 altered) 2 104 (2,2) :=
    (Code.forecast_sound altered_forecast.2.2).highway.1
  intro n hn
  by_cases he : n=1
  · subst n
    obtain ⟨ha,hb⟩ := altered_one
    obtain ⟨hx,hd⟩ := Prod.mk.inj ha
    obtain ⟨hx',hd'⟩ := Prod.mk.inj hb
    rw [show 1+104=105 by rfl,hx,hd,hx',hd']
    exact ⟨rfl,rfl⟩
  exact h n (by omega)

private theorem wrong_way (k : Nat) (hk : 0<k) :
    (run (seed 102 altered) (104*k)).dir=.west := by
  have hh := (powers_of_shift altered_shift (k-1) 104 (by decide)).2
  rw [show 104+104*(k-1)=104*k by omega] at hh
  exact hh.trans altered_west

theorem altered_exact {T P : Nat} {v : Point} (hp : 0<P) :
    HighwayFrom (seed 102 altered) T P v ↔ 1≤T ∧ Multiple (2,2) 104 v P := by
  constructor
  · intro h
    have hm : Multiple (2,2) 104 v P :=
      (Code.forecast_sound altered_forecast.2.2).multiple hp h
    refine ⟨?_,hm⟩
    obtain ⟨k,hk,_,rfl⟩ := hm
    by_cases ht : T=0
    · subst T
      have hd := (h 0 (Nat.le_refl _)).2
      rw [Nat.zero_add,run_zero,wrong_way _ hk,(seed_pose _ _).2] at hd
      contradiction
    omega
  rintro ⟨ht,k,_,rfl,rfl⟩ i hi
  exact powers_of_shift altered_shift k i (by omega)

theorem transient_witness :
    ∃ l : List Int, Productive 102 l ∧ (∀ v P, test v P l=false) ∧
      FiniteSupport (seed 102 l).board ∧
      HighwayFrom (seed 102 l) 1 104 (2,2) ∧
      ∀ P v, 0<P → ¬HighwayFrom (seed 102 l) 0 P v := by
  exact ⟨altered,altered_productive.mpr (Nat.le_refl _),altered_never,seed_finite _ _,
    altered_shift,fun _ _ hp h => Nat.not_succ_le_zero 0 ((altered_exact hp).mp h).1⟩

#print axioms altered_shift
#print axioms altered_exact
#print axioms transient_witness

end LangtonsAnt.FreshPieces.Fold.Sample
