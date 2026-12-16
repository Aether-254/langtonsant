import TurnHalf

/-!
# All compatible read rotations split into exactly two k-cycles for odd primitive masks
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns

variable {m : List Bool} {z k u y : Nat}

theorem halves (hm : Primitive m) (hz : Accept m z k) (ho : m.length%2≠0)
    (hu : Companion m z k u) : Family m z k y ↔ Visit m z y ∨ Visit m u y := by
  rw [visit_iff hm hz,visit_iff hm hu.1]
  have hw := (joint hm hz).2.1.1
  have he (i : Nat) : tick (half m.length) i=m.length*(2*i) := by
    rw [tick,half,ite_eq_right ho,Nat.mul_comm 2 m.length,Nat.mul_assoc]
  have ht (i : Nat) : m.length+tick (half m.length) i=m.length*(2*i+1) := by
    rw [he,Nat.mul_succ,Nat.add_comm]
  constructor
  · rintro ⟨hy,i,hi⟩
    by_cases h : i%2=0
    · left
      exact ⟨hy,i/2,by rw [he,show 2*(i/2)=i by omega];exact hi⟩
    right
    exact ⟨hy,i/2,by rw [hu.2,compose hw,ht,show 2*(i/2)+1=i by omega];exact hi⟩
  rintro (⟨hy,i,hi⟩|⟨hy,i,hi⟩)
  · exact ⟨hy,2*i,by rwa [he] at hi⟩
  exact ⟨hy,2*i+1,by rwa [hu.2,compose hw,ht] at hi⟩

theorem odd_pair (hm : Primitive m) (hz : Accept m z k) (ho : m.length%2≠0) :
    ∃ u, Companion m z k u ∧
      (∀ y, Family m z k y ↔ Visit m z y ∨ Visit m u y) ∧
      (∀ y, ¬(Visit m z y ∧ Visit m u y)) ∧
      (∀ y, Companion m u k y ↔ advance m z=some y) := by
  obtain ⟨u,hu,_⟩ := companion hm hz
  exact ⟨u,hu,fun _ => halves hm hz ho hu,disjoint hm hz ho hu,fun _ => double hm hz ho hu⟩

theorem odd_phases (hm : Primitive m) (hz : Accept m z k) (ho : m.length%2≠0) :
    ∃ x : Nat → Nat, x 0=z ∧
      (∀ i, Accept m (x i) k ∧ label m (x i) k=reroot (label m z k) (m.length*i)) ∧
      (∀ i, Companion m (x i) k (x (i+1))) ∧
      (∀ i, advance m (x i)=some (x (i+2))) ∧
      (∀ i j, x i=x j ↔ i%(2*k)=j%(2*k)) ∧
      (∀ y, Family m z k y ↔ ∃ i<2*k, x i=y) := by
  let w := label m z k
  have hj := joint hm hz
  have hw : Primitive w := hj.2.1
  have hh (i : Nat) : ∃ y, Accept m y k ∧ label m y k=reroot w (m.length*i) :=
    supplied hm (hj.advance (Nat.dvd_mul_right m.length i)) ((phase_size _ _).trans (label_size _ _ _))
  let x := fun i => (hh i).choose
  have hx (i : Nat) : Accept m (x i) k ∧ label m (x i) k=reroot w (m.length*i) :=
    (hh i).choose_spec
  have hzero : x 0=z := by
    have he := (hx 0).2
    rw [Nat.mul_zero] at he
    have hp := (word_timed hz.pool hm).2
    have hv : reroot w 0=w := by
      have ht := hp.move hw.1 0
      rw [Nat.add_zero] at ht
      have heq := ht.block
      rw [phase_size,hp.block] at heq
      exact heq.symm
    exact (injective hm (hx 0).1 hz (he.trans hv)).1
  have hs (i : Nat) : Companion m (x i) k (x (i+1)) := by
    refine ⟨(hx _).1,?_⟩
    rw [(hx _).2,(hx _).2,compose hw.1,Nat.mul_succ]
  have he (i j : Nat) : x i=x j ↔ i%(2*k)=j%(2*k) := by
    have hl : w.length=m.length*(2*k) := by
      rw [show w=label m z k from rfl,label_size,tick,half,ite_eq_right ho,
        Nat.mul_comm 2 m.length,Nat.mul_assoc]
    have hp := phase_same hw (m.length*i) (m.length*j)
    rw [hl,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at hp
    constructor
    · intro h
      have hq := (hx i).2.symm.trans
        ((congrArg (fun y => label m y k) h).trans (hx j).2)
      exact Nat.mul_left_cancel hm.1 (hp.mp hq)
    intro h
    exact (injective hm (hx i).1 (hx j).1
      ((hx i).2.trans ((hp.mpr (congrArg (m.length*·) h)).trans (hx j).2.symm))).1
  refine ⟨x,hzero,hx,hs,fun i => (double hm (hx i).1 ho (hs i)).mp (hs _),he,?_⟩
  intro y
  constructor
  · rintro ⟨hy,i,hi⟩
    have ht : x i=y := (injective hm (hx i).1 hy ((hx i).2.trans hi.symm)).1
    refine ⟨i%(2*k),Nat.mod_lt _ (Nat.mul_pos (by decide) hz.1.1),?_⟩
    exact ((he _ i).mpr (Nat.mod_mod ..)).trans ht
  rintro ⟨i,_,rfl⟩
  exact ⟨(hx i).1,i,(hx i).2⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.halves
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.odd_pair
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.odd_phases
