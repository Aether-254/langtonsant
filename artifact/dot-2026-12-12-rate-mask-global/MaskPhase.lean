import MaskDecision

/-!
# Cyclic shifts of a prescribed mask use the same trajectory with a changed onset
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks

def reroot (l : List Bool) (k : Nat) :=
  (List.range l.length).map fun i => l[(k+i)%l.length]?.getD false

variable {l : List Bool} {v : View} {T k : Nat}

theorem phase_size (l : List Bool) (k : Nat) : (reroot l k).length=l.length := by
  simp [reroot]

theorem phase_bit (h : 0<l.length) (k n : Nat) :
    (reroot l k)[n%(reroot l k).length]?.getD false=l[(k+n)%l.length]?.getD false := by
  rw [phase_size,reroot,List.getElem?_map,List.getElem?_range (Nat.mod_lt n h)]
  change l[(k+n%l.length)%l.length]?.getD false=_
  rw [Nat.add_mod_mod]

theorem Pattern.forward (h : Pattern v T l) (hq : 0<l.length) (k : Nat) :
    Pattern v (T+k) (reroot l k) := by
  intro n
  rw [Nat.add_assoc,h,phase_bit hq]

theorem Pattern.restore (h : Pattern v T (reroot l k)) (hq : 0<l.length) :
    Pattern v (T+(l.length-k%l.length)) l := by
  intro n
  rw [Nat.add_assoc,h,phase_bit hq,←Nat.mod_add_mod,←Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt k hq)),Nat.add_mod_left]

theorem phase_iff (l : List Bool) (k : Nat) : Occurs (reroot l k) ↔ Occurs l := by
  constructor
  · rintro ⟨hq,v,T,hl,h⟩
    rw [phase_size] at hq
    exact ⟨hq,v,_,hl,h.restore hq⟩
  rintro ⟨hq,v,T,hl,h⟩
  exact ⟨by rwa [phase_size],v,_,hl,h.forward hq k⟩

theorem verdict_phase (l : List Bool) (k : Nat) : verdict (reroot l k)=verdict l := by
  rw [Bool.eq_iff_iff,verdict_iff,verdict_iff,phase_iff]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.phase_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.phase_bit
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Pattern.forward
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Pattern.restore
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.phase_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.verdict_phase
