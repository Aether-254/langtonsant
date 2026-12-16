import BeamRise

/-!
# A fixed arithmetic progression of marks forces a translating physical block
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

def name (v : View) (t q i : Nat) := word (run v.s (launch t q)) q i

def Produced (s : State) (U P k : Nat) : Prop :=
  ∃ w : Point, (k≤w.1.natAbs ∨ k≤w.2.natAbs) ∧ HighwayFrom s U P w ∧
    ∀ r, readColor s (U+r)=readColor s (U+r+P)

variable {v : View} {t q i j k U P : Nat}

theorem name_yaw (v : View) (t q i : Nat) : name v.yaw t q i=name v t q i := by
  simp only [name,View.yaw,rotate_run,word,rotate_readColor]

theorem Produced.unyaw (h : Produced v.yaw.s U P k) : Produced v.s U P k := by
  obtain ⟨w,hk,hh,hr⟩ := h
  change HighwayFrom (rotateState .east v.s) _ _ _ at hh
  have ht := hh.rotate (inverseRotation .east)
  rw [rotateState_inverse] at ht
  simp only [View.yaw,rotate_readColor] at hr
  exact ⟨_,by simp only [inverseRotation,rotatePoint,Int.natAbs_neg];exact hk.symm,ht,hr⟩

theorem Spokes.east (h : Spokes v t q (q+samples q)) (hq : 0<q) (hl : v.Legit)
    (hi : i<j) (hj : j≤budget q) (he : name v t q i=name v t q j)
    (hd : v.facing (t+tick q q)=.east) :
    Produced v.s (launch t q+tick q i) (tick q (j-i)) (j-i) := by
  obtain ⟨hv,hh,hr⟩ := (h.posts hq hl hd).lock hq hi (by unfold samples;omega) (same_of_word he)
  refine ⟨vector (run v.s (launch t q)) (tick q i) (tick q (j-i)),?_,?_,?_⟩
  · left;omega
  · intro n hn
    have hw := hh (n-launch t q) (by omega)
    rw [←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)] at hw
    exact hw
  intro r
  have hh := hr r
  unfold readColor at hh ⊢
  simp only [←run_add,←Nat.add_assoc] at hh
  exact hh

theorem Spokes.collision (h : Spokes v t q (q+samples q)) (hq : 0<q) (hl : v.Legit)
    (hi : i<j) (hj : j≤budget q) (he : name v t q i=name v t q j) :
    Produced v.s (launch t q+tick q i) (tick q (j-i)) (j-i) := by
  cases hd : v.facing (t+tick q q) with
  | east => exact h.east hq hl hi hj he hd
  | north => exact Produced.unyaw (h.yaw.east hq (v.yaw_legit hl) hi hj
      (by rw [name_yaw,name_yaw,he]) (by rw [View.yaw_facing,hd];rfl))
  | west => exact Produced.unyaw (Produced.unyaw (h.yaw.yaw.east hq
      (v.yaw.yaw_legit (v.yaw_legit hl)) hi hj (by simp only [name_yaw,he])
      (by rw [View.yaw_facing,View.yaw_facing,hd];rfl)))
  | south => exact Produced.unyaw (Produced.unyaw (Produced.unyaw (h.yaw.yaw.yaw.east
      hq (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl))) hi hj
      (by simp only [name_yaw,he]) (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,hd];rfl))))

theorem Spokes.force (h : Spokes v t q (q+samples q)) (hq : 0<q) (hl : v.Legit) :
    ∃ i k : Nat, 0<k ∧ i+k≤budget q ∧ ∃ w : Point,
      (k≤w.1.natAbs ∨ k≤w.2.natAbs) ∧
      HighwayFrom v.s (launch t q+tick q i) (tick q k) w ∧
      ∀ r, readColor v.s (launch t q+tick q i+r)=
        readColor v.s (launch t q+tick q i+r+tick q k) := by
  obtain ⟨i,j,hi,hj,he⟩ := duplicate (run v.s (launch t q)) q
  exact ⟨i,j-i,by omega,by omega,h.collision hq hl hi hj he⟩

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.name_yaw
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Produced.unyaw
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Spokes.east
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Spokes.collision
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Spokes.force
