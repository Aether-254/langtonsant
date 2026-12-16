import ChartSum

/-!
# Terminal stamps are constant on each first-return cycle of the compressed graph
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

-- Keep elaboration from reducing a symbolic edge when passing a guide.
attribute [local irreducible] Local

/-- A guide with no successful terminal stamp on any break. -/
def Failure (m : List Bool) (r b : Nat → Nat) :=
  Guide (advance m) r b ∧ ∀ z k, Claim (advance m) r z k → ¬Stamp m z k

variable {l w : List Bool} {z y i k P : Nat} {r b : Nat → Nat}

theorem carry (hz : Accept (shrink l) z k)
    (hw : walk (advance (shrink l)) z i=some y) :
    Accept (shrink l) y k ∧ label (shrink l) y k=
      reroot (label (shrink l) z k) (tick (half (shrink l).length) i) :=
  Turns.carry (shrink_primitive hz.sound.2.1) hz hw

theorem same_stamp (hc : Circuit (advance (shrink l)) z k)
    (hw : walk (advance (shrink l)) z i=some y) :
    Stamp (shrink l) z k ↔ Stamp (shrink l) y k := by
  refine ⟨fun hs => (carry ⟨hc,hs⟩ hw).1.2,fun hs => ?_⟩
  rw [Turns.loop_mod hc.2.1 i] at hw
  exact (carry ⟨rotate hc hw,hs⟩ (back hc.2.1 (Nat.le_of_lt (Nat.mod_lt i hc.1)) hw)).1.2

theorem positive (h : Guide (advance (shrink l)) r b) :
    Occurs l ↔ ∃ z k, Claim (advance (shrink l)) r z k ∧ Stamp (shrink l) z k := by
  rw [Spindle.occurs_iff]
  constructor
  · rintro ⟨z,k,hz⟩
    obtain ⟨_,hw,ht⟩ := selected h hz.1
    exact ⟨b z,k,ht,(same_stamp hz.1 hw).mp hz.2⟩
  rintro ⟨z,k,ht,hs⟩
  exact ⟨z,k,circuit h ht,hs⟩

theorem negative (h : Guide (advance (shrink l)) r b) :
    (¬Occurs l) ↔ Failure (shrink l) r b := by
  rw [positive h]
  exact ⟨fun hn => ⟨h,fun z k hc hs => hn ⟨z,k,hc,hs⟩⟩,fun hh ⟨z,k,hc,hs⟩ => hh.2 z k hc hs⟩

theorem periods (h : Guide (advance (shrink l)) r b) :
    OccursWith l P ↔ ∃ z k, Claim (advance (shrink l)) r z k ∧ Stamp (shrink l) z k ∧
        tick (half (shrink l).length) k=P := by
  rw [Spindle.with_iff]
  constructor
  · rintro ⟨z,k,hz,hp⟩
    obtain ⟨_,hw,ht⟩ := selected h hz.1
    exact ⟨b z,k,ht,(same_stamp hz.1 hw).mp hz.2,hp⟩
  rintro ⟨z,k,ht,hs,hp⟩
  exact ⟨z,k,⟨circuit h ht,hs⟩,hp⟩

theorem words (h : Guide (advance (shrink l)) r b) :
    Joint l w ↔ ∃ z k, Claim (advance (shrink l)) r z k ∧ Stamp (shrink l) z k ∧
      ∃ i<k, reroot (label (shrink l) z k) (tick (half (shrink l).length) i)=w := by
  rw [Spindle.joint_iff]
  constructor
  · rintro ⟨z,k,hz,rfl⟩
    obtain ⟨hi,hw,ht⟩ := selected h hz.1
    have ha := (carry hz hw).1
    have hb := back hz.1.2.1 (Nat.le_of_lt hi) hw
    rw [Turns.loop_mod ha.1.2.1 (k-r z)] at hb
    exact ⟨b z,k,ht,ha.2,_,Nat.mod_lt _ ha.1.1,(carry ha hb).2.symm⟩
  rintro ⟨z,k,ht,hs,i,_,rfl⟩
  have hz : Accept (shrink l) z k := ⟨circuit h ht,hs⟩
  obtain ⟨x,hx,rfl,_⟩ := circuit_iff.mp hz.1
  exact ⟨x i,k,carry hz (follows_walk hx i)⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.carry
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.same_stamp
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.positive
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.negative
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.periods
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.words
