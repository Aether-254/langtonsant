import TurnShift

/-!
# On odd masks a q-shift is a square root of one edge and cannot stay in its cycle
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns

def Companion (m : List Bool) (z k u : Nat) :=
  Accept m u k ∧ label m u k=reroot (label m z k) m.length

variable {m : List Bool} {z k y u t i : Nat}

theorem companion (hm : Primitive m) (hz : Accept m z k) :
    ∃ u, Companion m z k u ∧ ∀ y, Companion m z k y → y=u := by
  have hw := (joint hm hz).advance (Nat.dvd_refl m.length)
  obtain ⟨u,hu,he⟩ := supplied hm hw ((phase_size _ _).trans (label_size _ _ _))
  exact ⟨u,⟨hu,he⟩,fun _ hy => (injective hm hy.1 hu (hy.2.trans he.symm)).1⟩

theorem matched (hm : Primitive m) (hz : Accept m z k) (hu : Companion m z k u)
    (hx : walk (advance m) z i=some y) (ht : walk (advance m) u i=some t) :
    Companion m y k t := by
  obtain ⟨_,he⟩ := carry hm hz hx
  obtain ⟨ha,hb⟩ := carry hm hu.1 ht
  have hw := (joint hm hz).2.1.1
  refine ⟨ha,?_⟩
  rw [hb,he,hu.2,compose hw,compose hw,Nat.add_comm m.length]

theorem double (hm : Primitive m) (hz : Accept m z k) (ho : m.length%2≠0)
    (hu : Companion m z k u) : Companion m u k y ↔ advance m z=some y := by
  have hw := (joint hm hz).2.1.1
  have he : tick (half m.length) 1=m.length+m.length := by
    rw [half,ite_eq_right ho,tick,Nat.mul_one];omega
  change _ ↔ walk (advance m) z 1=some y
  rw [walk_label hm hz,he]
  unfold Companion
  rw [hu.2,compose hw]

theorem disjoint (hm : Primitive m) (hz : Accept m z k) (ho : m.length%2≠0)
    (hu : Companion m z k u) (y : Nat) :
    ¬(Visit m z y ∧ Visit m u y) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  have hw := (joint hm hz).2.1
  have hd : 2∣(label m z k).length := by
    rw [label_size,tick,Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hh := (carry hm hz hi).2.symm.trans (carry hm hu.1 hj).2
  rw [hu.2,compose hw.1] at hh
  have := phase_parity hw hd hh
  rw [stride_even,Nat.add_mod,stride_even] at this
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.companion
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.matched
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.double
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.disjoint
