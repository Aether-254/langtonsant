import OrbitRepeat

/-!
# The phase dictated by a cyclic contact at offset r
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

variable {l : List Bool} {r T : Nat} {v : View} {u : Point}

/-- A contact starts at phase 94; the aligned turn word begins 426
    ticks later. All times are departure offsets. -/
def phase (r : Nat) := (104-(r+426)%104)%104

theorem short (r : Nat) : phase r<104 := Nat.mod_lt _ (by decide)

theorem alignment (T r : Nat) : (T+r+426+phase r)%104=T%104 := by
  unfold phase;omega

theorem late_phase (hl : 0<l.length) (ha : Pattern v T l)
    (hs : StandardHighwayFrom v.s (T+r+426) u) :
    scan l=some (phase r) := by
  obtain ⟨N,_,hn⟩ := late (v:=v) hs
  let A := T+l.length*(104*N)
  have hu : N≤A := by
    have hh := Nat.le_mul_of_pos_left (104*N) hl
    unfold A;omega
  have hh : Pattern v A l := pattern_advance ha (Nat.dvd_mul_right _ _)
  have he := (hn A hu l hl).mp hh
  have hm : (A+104-(T+r+426)%104)%104=phase r := by
    dsimp [A,phase];rw [Nat.mul_left_comm];omega
  rwa [hm] at he

theorem tempo (r i : Nat) :
    expected (phase r+(r+i))=decide (i%104=0 ∨ i%104=14 ∨ i%104=47 ∨ i%104=57) := by
  rw [Bool.eq_iff_iff,expected,decide_eq_true_iff,decide_eq_true_iff]
  unfold phase;omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.short
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.alignment
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.late_phase
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.tempo
