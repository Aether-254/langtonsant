import FringeLetter

/-!
# A fresh finite witness translating immediately, without a transient
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

variable {m n i k : Nat} {s : State} {X Y : Int} {a : Letter} {v : View}

theorem Infinite.shifted (h : Infinite m s X Y) (i : Nat) :
    Infinite m (run s (ticks m i)) (X+i) (Y-i) := by
  intro n
  have p := shift (h (n+2*i)) (i:=i) (by omega)
  rwa [Nat.add_sub_cancel] at p

theorem Infinite.signal (h : Infinite m (sample m a).s 0 0) :
    Silent (sample m a) (delay m-1) ∧ Train (sample m a) (delay m-1) (delay m) := by
  have hf : Frame (sample m a) 0 m 0 0 := Frame.seeded (Nat.sub_le _ _)
  obtain ⟨hs,ht⟩ := restore h rfl hf
  rw [Nat.zero_add] at ht
  refine ⟨?_,ht⟩
  intro j hj
  simpa only [Nat.zero_add] using hs j (by omega)

/-- The first marked *departure* is q−1, not zero. -/
theorem signal_zero (hs : Silent v (delay m-1)) (ht : Train v (delay m-1) (delay m)) :
    ∀ j, v.front j ↔ (j+1)%delay m=0 := by
  intro j
  by_cases he : j<delay m-1
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨fun hf => (hs j he hf).elim,by omega⟩
  have h := ht (j-(delay m-1))
  rw [Nat.add_sub_of_le (by omega)] at h
  rw [show j+1=(j-(delay m-1))+delay m by unfold delay at *;omega,Nat.add_mod_right]
  exact h

theorem at_origin (hm : 0<m) (h : Occurs m) :
    ∃ a : Letter, Bounded m a ∧ Infinite m (sample m a).s 0 0 ∧
      ∃ k : Nat, 0<k ∧ k≤slots m ∧
        HighwayFrom (sample m a).s 0 (ticks m k) (k,-(k:Int)) := by
  obtain ⟨s,X,Y,p⟩ := h.trail (2*slots m)
  obtain ⟨i,k,hk,hi,hg⟩ := repetition p hm (by omega)
  have hp : Infinite m s X Y := keep p hk (by omega) hg
  have ht := hp.shifted i
  have hv := (code_address (first (ht 1) (by decide)) hm).1
  refine ⟨_,hv,reseed ht hm,k,hk,by omega,(follow_all ht hm).highway ?_⟩
  intro j _
  rw [←run_add,←run_add,←Nat.add_assoc]
  exact hg _ (Nat.le_add_right _ _)

/-- Existence over arbitrary ink boxes and arbitrary pasts is equivalent
to a bounded compressed seed translating physically from time zero. -/
theorem immediate_iff (hm : 0<m) :
    Occurs m ↔ ∃ a : Letter, Bounded m a ∧
      (harvest m a).black.length≤area m ∧ (box m (harvest m a)).Legit ∧
      (∀ j, (box m (harvest m a)).front j ↔ (j+1)%delay m=0) ∧
      ∃ k : Nat, 0<k ∧ k≤slots m ∧
        HighwayFrom (harvest m a).toState 0 (delay m*(2*k)) (k,-(k:Int)) := by
  constructor
  · intro h
    obtain ⟨a,ha,ht,k,hk,hu,hg⟩ := at_origin hm h
    obtain ⟨hs,hq⟩ := ht.signal
    have he : box m (harvest m a)=sample m a := box_model _ _ _
    refine ⟨a,ha,patch_size _ _,he.symm ▸ sample_legit m a,
      by rw [he];exact signal_zero hs hq,k,hk,hu,?_⟩
    change HighwayFrom (box m (harvest m a)).s _ _ _
    rw [he]
    exact hg
  rintro ⟨a,_,_,hl,ht,_⟩
  refine ⟨box m (harvest m a),delay m-1,hl,?_⟩
  intro j
  rw [ht,show delay m-1+j+1=j+delay m by unfold delay;omega,Nat.add_mod_right]

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Infinite.shifted
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Infinite.signal
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.signal_zero
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.at_origin
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.immediate_iff
