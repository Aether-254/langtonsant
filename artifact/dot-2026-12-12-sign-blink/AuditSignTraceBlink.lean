import SignTraceBlink

namespace LangtonsAnt.SignTrace.Grid.Blink

example {s : State} {T : Nat} (h : NoPulse s T 104) :
    ∃ W L, Width s T 104 W ∧ Log s T 104 L ∧ L.length≤104*(W/4) := by
  obtain ⟨W,hw⟩ := width (transient h (by decide)) T 104
  obtain ⟨L,_,hl,hr⟩ := losses h (by decide) hw
  exact ⟨W,L,hw,hr,hl⟩

example {s : State} {T : Nat} (h : NoPulse s T 104) :
    ∃ L : List (Nat × Nat), L.Nodup ∧ L.length≤2600 ∧
      ∀ i j, (i,j)∈L ↔ Defect s T 104 i j :=
  ordered_gains h (by decide) (by decide : 4∣104) (by decide)

example {s : State} (hf : FiniteSupport s.board) :
    (¬∃ U v, HighwayFrom s U 104 v) ↔ ∀ T, Pulse s T 104 := forever hf 104

example {s : State} (hf : FiniteSupport s.board) (P : Nat) :
    (∃ T, Reverse s T P) ↔ ∃ U v, HighwayFrom s U P v :=
  reverse_iff.trans (finite_board hf P)

#print axioms gains
#print axioms from_forward
#print axioms from_reverse
#print axioms permanent
#print axioms trapped_pair
#print axioms pull_ordered
#print axioms pull
#print axioms union
#print axioms recurrent_phase
#print axioms shift
#print axioms impossible
#print axioms transient
#print axioms width
#print axioms retreats
#print axioms bounded
#print axioms unique_ordered
#print axioms unique
#print axioms size
#print axioms enough
#print axioms losses
#print axioms settle
#print axioms forward_tail
#print axioms joined
#print axioms off
#print axioms chain
#print axioms gain_unique
#print axioms sides
#print axioms charged
#print axioms ordered_gains
#print axioms no_pulse
#print axioms backwards
#print axioms joint
#print axioms forward_iff
#print axioms reverse_iff
#print axioms translation_iff
#print axioms forever

end LangtonsAnt.SignTrace.Grid.Blink
