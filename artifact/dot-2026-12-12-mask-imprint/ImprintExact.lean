import ImprintRepeat

/-!
# One literal geometric comparison instead of record, consistency and period checks
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint

/-- Repeat the mask at the supplied literal phase. -/
def target (m : List Bool) (P : Nat) := (List.range P).map (atBit m)

/-- No reference to a board, rootLen or a history rectangle. -/
def agrees (m w : List Bool) := Gauge.profile w==target m w.length

variable {m w : List Bool} {P i : Nat}

theorem target_bits (hp : 0<P) (hd : m.length∣P) : atBit (target m P)=atBit m := by
  funext i
  have hh : (target m P).length=P := by simp [target]
  rw [atBit,hh,target,List.getElem?_map,List.getElem?_range (Nat.mod_lt i hp)]
  exact ((cyclic m).of_dvd hd).mod_eq i

theorem compare (hw : 0<w.length) (hd : m.length∣w.length) :
    agrees m w=true ↔ atBit (Gauge.profile w)=atBit m := by
  rw [agrees,beq_iff_eq,←target_bits hw hd]
  exact ⟨congrArg atBit, Gauge.ext (by simp [Gauge.size,target])⟩

theorem predicts (h : Audit.Written w) (hm : 0<m.length) (hd : m.length∣w.length) :
    agrees m w=true ↔ Joint m (shrink w) := by
  rw [compare h.1 hd,Gauge.joint,Audit.root_written,and_iff_right h,←repeat_extract h]
  exact (Gauge.equal (by rw [Gauge.size];exact h.1) hm).symm

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.target_bits
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.compare
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.predicts
