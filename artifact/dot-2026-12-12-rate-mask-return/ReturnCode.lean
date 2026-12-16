import ReturnPass

/-!
# Boolean physical check from two black-list snapshots and two read prefixes
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

def matching (s : State) (p a k : Nat) : Bool :=
  (List.range (window p a)).all fun i => readColor s i == readColor s (i+tick p k)

def physical (f : FiniteState) (p a k : Nat) : Bool :=
  let s := f.toState
  let P := tick p k
  decide (0<P) && blank f && blank (f.run P) &&
    decide ((run s P).dir=s.dir) && decide ((vector s 0 P).1=↑(k*a)) &&
    matching s p a k &&
    (List.range P).all fun j => decide (s.pos.1≤(run s (window p a+j)).pos.1)

variable {s : State} {f : FiniteState} {p a k : Nat}

theorem matching_iff : matching s p a k=true ↔ Matches s p a k := by
  simp only [matching,List.all_eq_true,List.mem_range,beq_iff_eq,Matches]

theorem physical_iff : physical f p a k=true ↔ Pass f.toState p a k := by
  simp only [physical,Bool.and_eq_true,blank_iff,FiniteState.toState_run,decide_eq_true_eq,
    matching_iff,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hp,hf⟩,hl⟩,hd⟩,hx⟩,hh⟩,hc⟩
    exact ⟨hp,hf,hl,hd,hx,hh,hc⟩
  exact fun h => ⟨⟨⟨⟨⟨⟨h.positive,h.first⟩,h.last⟩,h.facing⟩,h.price⟩,h.same⟩,h.cover⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.matching_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.physical_iff
