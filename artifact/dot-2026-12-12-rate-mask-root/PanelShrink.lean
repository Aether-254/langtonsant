import PanelRoot

/-!
# Taking a primitive prefix preserves the literal mask at the very same onset
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord

def shrink (l : List Bool) := l.take (rootLen l)

variable {l : List Bool} {v : View} {T : Nat}

theorem shrink_nil : shrink []=[] := rfl

theorem shrink_length (hq : 0<l.length) : (shrink l).length=rootLen l := by
  rw [shrink,List.length_take,Nat.min_eq_left (Nat.le_of_dvd hq (root_dvd hq))]

theorem shrink_size (l : List Bool) : 0<(shrink l).length ↔ 0<l.length := by
  constructor
  · rw [shrink,List.length_take];omega
  intro h
  rw [shrink_length h]
  exact (root_least h).1

theorem shrink_bits (l : List Bool) : atBit (shrink l)=atBit l := by
  by_cases hq : 0<l.length
  · have hu := root_least hq
    have hm := Nat.le_of_dvd hq (root_dvd hq)
    funext i
    have he := Nat.mod_lt i hu.1
    rw [atBit,shrink_length hq,shrink,List.getElem?_take_of_lt he,←hu.2.1.mod_eq i,atBit]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le he hm)]
  have hx : l=[] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hx,shrink_nil]

theorem shrink_primitive (hq : 0<l.length) : Primitive (shrink l) := by
  rw [Primitive,shrink_length hq,shrink_bits]
  exact root_least hq

theorem shrink_fixed (h : Primitive l) : shrink l=l := by
  rw [shrink,(root_eq_iff h.1).mpr h,List.take_of_length_le (Nat.le_refl _)]

theorem shrink_pattern : Pattern v T (shrink l) ↔ Pattern v T l := by
  change (∀ i, lamp v (T+i)=atBit (shrink l) i) ↔ (∀ i, lamp v (T+i)=atBit l i)
  rw [shrink_bits]

theorem shrink_occurs (l : List Bool) : Occurs (shrink l) ↔ Occurs l := by
  simp only [Occurs,shrink_size,shrink_pattern]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.shrink_nil
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.shrink_length
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.shrink_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.shrink_bits
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.shrink_primitive
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.shrink_fixed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.shrink_pattern
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.shrink_occurs
