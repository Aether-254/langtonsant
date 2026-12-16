import GaugeGlobal

/-!
# Primitive mask extraction and uniqueness at the observed origin
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

/-- Output the literal primitive prefix, not a lexicographic rotation. -/
def extract (w : List Bool) := shrink (profile w)

variable {w l m : List Bool}

theorem ext (hs : l.length=m.length) (hb : atBit l=atBit m) : l=m := by
  refine List.ext_getElem hs (fun i hi hj => ?_)
  have h := congrFun hb i
  rw [atBit,atBit,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,
    List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at h
  exact h

theorem literal (hl : Primitive l) (hm : Primitive m) (hb : atBit l=atBit m) : l=m := by
  apply ext _ hb
  refine Nat.le_antisymm (hl.2.2 _ hm.1 ?_) (hm.2.2 _ hl.1 ?_)
  · rw [hb];exact hm.2.1
  rw [←hb];exact hl.2.1

theorem equal (hl : 0<l.length) (hm : 0<m.length) :
    shrink l=shrink m ↔ atBit l=atBit m := by
  constructor
  · intro he
    rw [←shrink_bits l,←shrink_bits m,he]
  intro hb
  exact literal (shrink_primitive hl) (shrink_primitive hm) (by rw [shrink_bits,shrink_bits,hb])

theorem primitive (hw : Primitive w) : Primitive (extract w) :=
  shrink_primitive (by rw [size];exact hw.1)

theorem root (h : Joint l w) : extract w=shrink l :=
  (equal (by rw [size];exact h.2.1.1) h.1).mpr (exact_profile h)

theorem unique (h : Joint l w) (h' : Joint m w) : shrink l=shrink m :=
  (root h).symm.trans (root h')

theorem exchange (h : Joint l w) (he : shrink l=shrink m) : Joint m w := by
  rw [←joint_shrink,←he,joint_shrink]
  exact h

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.ext
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.literal
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.equal
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.primitive
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.root
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.unique
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.exchange
