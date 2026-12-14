import FoldNeeded

/-!
# Horizon is a property of a cyclic class

Changing the marked column or using a positive multiple of the same
translation does not change the exact detection horizon.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {v : Point} {P B n k : Nat} {l r : List Int}

theorem circuit_exact : circuit B l v.1.toNat=some (v,P) ↔
    test v P l=true ∧ horizon v P l≤B := by
  refine ⟨fun h => ⟨circuit_sound h,(test_cutoff (circuit_sound h)).mp h⟩,
    fun h => (test_cutoff h.1).mpr h.2⟩

theorem horizon_phase (ht : test v P l=true) (n : Nat) :
    horizon v P (climb P l n)=horizon v P l := by
  have hm := (test_positive ht).1
  have hp (u : List Int) (hu : test v P u=true) (j : Nat) (hj : j≤v.1.toNat) :
      horizon v P (climb P u j)≤horizon v P u := by
    rw [horizon_iff (test_climb hu j).1]
    intro i hi
    rw [←climb_add]
    have hf := (horizon_iff hu).mp (Nat.le_refl _)
    by_cases hh : j+i<v.1.toNat
    · exact hf _ hh
    rw [show j+i=v.1.toNat+(j+i-v.1.toNat) by omega,climb_add,(test_winding hu).1]
    exact hf _ (by omega)
  induction n with
  | zero => rfl
  | succ n ih =>
    have hg := (test_climb ht n).1
    have ha := hp _ hg 1 (by omega)
    have hb := hp _ (test_climb hg 1).1 (v.1.toNat-1) (by omega)
    rw [←climb_add,show 1+(v.1.toNat-1)=v.1.toNat by omega,(test_winding hg).1] at hb
    change horizon v P (climb P (climb P l n) 1)=horizon v P l
    exact (Nat.le_antisymm ha hb).trans ih

theorem horizon_cycle (ht : test v P l=true) (hr : test v P r=true)
    (hc : cycle P (readColor (seed P l)) r=true) : horizon v P r=horizon v P l := by
  obtain ⟨i,_,rfl⟩ := orbit_mem.mp ((orbit_iff_cycle ht).mpr ⟨hr,hc⟩)
  exact horizon_phase ht i

private theorem repeated (h : climb B l n=l) (k : Nat) :
    climb B l (n*k)=l ∧ winding B l (n*k)=k*winding B l n ∧
      elapsed B l (n*k)=elapsed B l n*k := by
  induction k with
  | zero => simp [climb,winding,elapsed]
  | succ k ih =>
    obtain ⟨ha,hy,ht⟩ := ih
    rw [Nat.mul_succ,climb_add,winding_add,elapsed_add,ha,hy,ht,Int.natCast_succ,
      Int.add_mul,Int.one_mul,Nat.mul_succ]
    exact ⟨h,rfl,rfl⟩

theorem circuit_power (h : circuit B l n=some (v,P)) (hk : 0<k) :
    circuit B l (n*k)=some (scalePoint v k,P*k) := by
  obtain ⟨hn,hv,ha,rfl,rfl⟩ := circuit_iff.mp h
  obtain ⟨hc,hw,he⟩ := repeated ha k
  refine circuit_iff.mpr ⟨Nat.mul_pos hn hk,?_,hc,?_,he⟩
  · intro j _
    rw [←Nat.div_add_mod j n,climb_add,(repeated ha (j/n)).1]
    exact hv _ (Nat.mod_lt _ hn)
  · apply Prod.ext
    · simp only [scalePoint,Int.natCast_mul,Int.mul_comm]
    exact hw

theorem test_power (ht : test v P l=true) (hk : 0<k) :
    test (scalePoint v k) (P*k) l=true :=
  circuit_sound (circuit_power (test_circuit ht (B:=P) (by omega)) hk)

theorem horizon_power (ht : test v P l=true) (hk : 0<k) :
    horizon (scalePoint v k) (P*k) l=horizon v P l := by
  have hm := (test_positive ht).1
  have hp := test_power ht hk
  have hn : (scalePoint v k).1.toNat=v.1.toNat*k := by
    change ((k:Int)*v.1).toNat=v.1.toNat*k
    rw [Int.mul_comm,Int.toNat_mul,Int.toNat_natCast] <;> omega
  apply Nat.le_antisymm
  · apply (test_cutoff hp).mp
    rw [hn]
    exact circuit_power ((test_cutoff ht).mpr (Nat.le_refl _)) hk
  · let B := horizon (scalePoint v k) (P*k) l
    have hh : circuit B l (v.1.toNat*k)=some (scalePoint v k,P*k) := by
      rw [←hn]
      exact (test_cutoff hp).mpr (Nat.le_refl _)
    have hPk : P≤P*k := by simpa using Nat.mul_le_mul_left P hk
    have hmk : v.1.toNat≤v.1.toNat*k := by simpa using Nat.mul_le_mul_left v.1.toNat hk
    obtain ⟨ha,hy,he⟩ := circuit_calibrated hh hmk
    obtain ⟨hb,hz,hu⟩ := test_horizon_cycle ht (B:=P*k) (by omega)
    apply (test_cutoff ht).mp
    refine circuit_iff.mpr ⟨by omega,?_,ha.trans hb,
      Prod.ext (Int.toNat_of_nonneg (Int.le_of_lt hm)) (hy.trans hz),he.trans hu⟩
    exact fun j hj => (circuit_iff.mp hh).2.1 j (by omega)

#print axioms circuit_exact
#print axioms horizon_phase
#print axioms horizon_cycle
#print axioms circuit_power
#print axioms test_power
#print axioms horizon_power

end LangtonsAnt.FreshPieces.Fold
