import TurnSlots

/-!
# Exact candidate count after additionally deleting prepost turns
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

def visible (p a : Nat) := free (holesAll p a) (List.range (window p a))
def bits (p a : Nat) := width p a-(gaps p a-1)
def size (p a : Nat) := 2^bits p a

theorem lengths (p a : Nat) :
    (visible p a).length+(gaps p a-1)=width p a := by
  obtain ⟨hn,he,hb⟩ := slots p a
  have hh := free_length hn (List.nodup_range (n:=window p a))
    (fun i hi => List.mem_range.mpr (hb i hi))
  rw [he,List.length_range] at hh
  unfold width visible
  omega

theorem visible_size (p a : Nat) : (visible p a).length=bits p a := by
  unfold bits
  have := lengths p a
  omega

theorem factor (p a : Nat) : size p a*2^(gaps p a-1)=cap p a := by
  have := lengths p a
  rw [visible_size] at this
  rw [size,←Nat.pow_add,this];rfl

theorem exact_factor (p a : Nat) : size p a*2^(2*gaps p a+(gaps p a-1))=limit p a := by
  rw [←index_factor,←factor,Nat.mul_assoc,Nat.add_comm (2*gaps p a),Nat.pow_add,
    Nat.pow_mul,show 2^2=4 by decide]

theorem smaller (p a : Nat) : size p a≤cap p a :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

theorem shrinks {p a : Nat} (ha : 0<a) (hh : 21*a≤p) :
    bits p a+29≤window p a ∧ size p a*536870912≤limit p a := by
  have hd := ten ha hh
  have he := lengths p a
  rw [visible_size] at he
  have := (saving ha hh).1
  rw [←exact_factor,show 536870912=2^29 by decide]
  exact ⟨by omega,Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.lengths
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.visible_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.factor
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.exact_factor
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.smaller
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.shrinks
