import ReturnLeast

/-!
# Least period by finite cyclic comparison of a list of bits
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord

def shiftOK (l : List Bool) (j : Nat) : Bool :=
  decide (0<j) && (List.range l.length).all fun i => atBit l (i+j)==atBit l i

def rootLen (l : List Bool) :=
  ((List.range (l.length+1)).find? (shiftOK l)).getD 0

variable {l : List Bool} {j k : Nat}

theorem shift_iff (hq : 0<l.length) :
    shiftOK l j=true ↔ 0<j ∧ ReadPeriod j (atBit l) := by
  simp only [shiftOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,beq_iff_eq]
  refine ⟨fun ⟨hj,hh⟩ => ⟨hj,?_⟩,fun ⟨hj,hh⟩ => ⟨hj,fun i _ => hh i⟩⟩
  intro n
  have he := hh (n%l.length) (Nat.mod_lt _ hq)
  unfold atBit at he ⊢
  rwa [Nat.mod_add_mod,Nat.mod_mod] at he

private theorem found_le
    (h : (List.range (l.length+1)).find? (shiftOK l)=some k)
    (he : shiftOK l j=true) : k≤j := by
  by_cases hj : k≤j
  · exact hj
  have hk := List.mem_range.mp (List.mem_of_find?_eq_some h)
  have hm : j∈List.range (l.length+1) := List.mem_range.mpr (by omega)
  obtain ⟨_,u,v,hu,hv⟩ := List.find?_eq_some_iff_append.mp h
  have ht := List.pairwise_lt_range (n:=l.length+1)
  rw [hu] at ht hm
  have hw := (List.pairwise_cons.mp (List.pairwise_append.mp ht).2.1).1
  rcases List.mem_append.mp hm with hl|hr
  · have hn := hv j hl
    rw [he] at hn
    contradiction
  rcases List.mem_cons.mp hr with rfl|hr
  · exact Nat.le_refl _
  exact Nat.le_of_lt (hw j hr)

theorem root_least (hq : 0<l.length) : LeastReadPeriod (rootLen l) (atBit l) := by
  have hh : ((List.range (l.length+1)).find? (shiftOK l)).isSome=true :=
    List.find?_isSome.mpr ⟨l.length,List.mem_range.mpr (by omega),
      (shift_iff hq).mpr ⟨hq,cyclic l⟩⟩
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp hh
  obtain ⟨hb,he⟩ := (shift_iff hq).mp (List.find?_some hk)
  rw [rootLen,hk]
  exact ⟨hb,he,fun j hj hp => found_le hk ((shift_iff hq).mpr ⟨hj,hp⟩)⟩

theorem root_dvd (hq : 0<l.length) : rootLen l∣l.length :=
  (root_least hq).dvd (cyclic _)

theorem root_eq_iff (hq : 0<l.length) :
    rootLen l=l.length ↔ Primitive l := by
  constructor
  · intro h
    have hp := root_least hq
    rwa [h] at hp
  intro hp
  have hl := root_least hq
  exact Nat.le_antisymm (Nat.le_of_dvd hq (root_dvd hq)) (hp.2.2 _ hl.1 hl.2.1)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.shift_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.root_least
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.root_dvd
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.root_eq_iff
