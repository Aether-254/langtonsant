import FoldRoute

/-!
# Exact period-independent graph criterion

Physical occurrences of the same normalized signature have identical
translated tails, regardless of the boards to their west. A closed
route exists with a prescribed positive horizontal displacement, rise
and duration exactly when the finite FIFO criterion succeeds, even
if the individual edges were obtained from different trajectories.
-/

namespace LangtonsAnt.FreshPieces.Fold
open DiagonalStrip EastExcursionReplay

variable {s a : State} {P k t u : Nat} {X Y Z W : Int} {v : Point} {l : List Int}

theorem Complete.matching (h : Complete s X Y l t) (g : Complete a Z W l u)
    (i : Nat) :
    Mirrors X (Z-X,W-Y) (run s (t+i)) (run a (u+i)) ∧
    readColor s (t+i)=readColor a (u+i) := by
  obtain ⟨hs,cs⟩ := h.reference (Nat.le_add_right t u) i
  obtain ⟨ha,ca⟩ := g.reference (Nat.le_add_left u t) i
  refine ⟨⟨?_,ha.2.1.trans hs.2.1.symm,?_⟩,cs.trans ca.symm⟩
  · rw [hs.1,ha.1]
    apply Prod.ext <;> simp only [addPoint] <;> omega
  · intro p hp
    let z : Point := (p.1-X,p.2-Y)
    have hz : 0≤z.1 := by dsimp [z];omega
    have he : addPoint z (Z,W)=addPoint p (Z-X,W-Y) := by
      apply Prod.ext <;> simp only [addPoint,z] <;> omega
    have he' : addPoint z (X,Y)=p := by
      apply Prod.ext <;> simp only [addPoint,z] <;> omega
    exact (by rw [←he,ha.2.2 z hz,←hs.2.2 z hz,he'])

theorem Complete.pump (h : Complete s X Y l t) (g : Complete s Z W l u) (hx : X<Z) :
    t<u ∧ HighwayFrom s t (u-t) (Z-X,W-Y) := by
  have ht := h.order g hx
  refine ⟨ht,?_⟩
  intro n hn
  have hm := (h.matching g (n-t)).1
  rw [show t+(n-t)=n by omega,show u+(n-t)=n+(u-t) by omega] at hm
  exact ⟨hm.1,hm.2.1⟩

theorem test_complete (ht : test v P l=true) (hk : (P:Int)≤(k:Int)*v.1) :
    Complete (seed P l) (k*v.1) (k*v.2) l (P*k) := by
  obtain ⟨_,hp⟩ := test_positive ht
  have hkp : 0<k := by
    by_cases hz : k=0
    · rw [hz,Int.natCast_zero,Int.zero_mul] at hk
      omega
    omega
  have hu := Nat.mul_pos hp hkp
  refine ⟨by rw [(seed_pose P l).1];omega,fun p h => seed_white _ _ p (by omega),
    hu,?_,test_emits ht hk⟩
  refine ⟨?_,fun _ hj => test_after ht (by omega)⟩
  apply pose_crossing
  · have hd := (test_block_reference ht k 0).1.2.1
    rw [Nat.add_zero,run_zero,(seed_pose P l).2] at hd
    rwa [Nat.sub_add_cancel hu]
  · have hx := test_block_x ht k 0
    rw [Nat.add_zero,run_zero,(seed_pose P l).1,Int.zero_add] at hx
    rwa [Nat.sub_add_cancel hu]

theorem test_route (ht : test v P l=true) :
    Route v.1.toNat l l v.2 P := by
  have hm := (test_positive ht).1
  have hk : (P:Int)≤(P:Int)*v.1 := by
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
      (show (1:Int)≤v.1 by omega) (Int.natCast_nonneg P)
  have hk' : (P:Int)≤((P+1:Nat):Int)*v.1 := by
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega
  have g := test_complete ht hk'
  rw [Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_mul,Int.one_mul,Nat.mul_succ] at g
  have hr := (test_complete ht hk).route (n:=v.1.toNat)
    (by rw [Int.toNat_of_nonneg (Int.le_of_lt hm)];exact g :
      Complete (seed P l) (P*v.1+v.1.toNat) (P*v.2+v.2) l (P*P+P))
  rwa [show P*v.2+v.2-P*v.2=v.2 by omega,show P*P+P-P*P=P by omega] at hr

theorem possible_iff_route (hm : 0<v.1) :
    possible v P=true ↔ ∃ l, Route v.1.toNat l l v.2 P := by
  constructor
  · intro hp
    obtain ⟨l,ht⟩ := possible_iff_test.mp hp
    exact ⟨l,test_route ht⟩
  · rintro ⟨l,hr⟩
    obtain ⟨_,N,hN⟩ := hr.pump (by omega)
    obtain ⟨hf,hs⟩ := hN N (Nat.le_refl _)
    rw [Int.toNat_of_nonneg (Int.le_of_lt hm)] at hs
    exact (possible_iff_highway hm).mpr ⟨_,hf,hs⟩

#print axioms Complete.matching
#print axioms Complete.pump
#print axioms test_complete
#print axioms test_route
#print axioms possible_iff_route

end LangtonsAnt.FreshPieces.Fold
