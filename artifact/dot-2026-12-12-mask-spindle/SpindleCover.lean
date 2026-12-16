import SpindleRoot

/-!
# Exact global occurrence, least periods and literal ordered read roots
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

open Punch.Bright

variable {m l w : List Bool} {k z P : Nat}

theorem Accept.bounds (h : Accept (shrink l) z k) :
    z<card (shrink l) ∧ 0<k ∧ k≤book.ceiling (shrink l) :=
  ⟨(graph_test h.1).1,h.1.1,book.all_hits h.pool⟩

theorem Accept.sound (h : Accept (shrink l) z k) :
    let m := shrink l
    let p := half m.length
    let f := ticket m z
    let P := tick p k
    let w := vector f.toState 0 P
    f.black.length+saving m≤Punch.width p (fee m) ∧
      0<l.length ∧ (boxed f).Legit ∧ Pattern (boxed f) (P+(2*p-anchor m-1)) l ∧
      HighwayFrom f.toState 0 P w ∧ RootWord.LeastReadPeriod P (readColor f.toState) ∧
      Minimal f.toState P :=
  ⟨ink _ _,pool_witness h.pool⟩

theorem joint_iff : Joint l w ↔
    ∃ z k, Accept (shrink l) z k ∧ label (shrink l) z k=w := by
  constructor
  · exact fun h => representative (shrink_primitive h.1) (joint_shrink.mpr h)
  rintro ⟨z,k,h,rfl⟩
  rw [←names_iff,mapped]
  exact List.mem_map.mpr ⟨(_,k),h.pool,rfl⟩

theorem label_size (m : List Bool) (z k : Nat) :
    (label m z k).length=tick (half m.length) k :=
  word_length _ _ _

theorem with_iff : OccursWith l P ↔
    ∃ z k, Accept (shrink l) z k ∧ tick (half (shrink l).length) k=P := by
  constructor
  · intro hp
    have hn := roster_iff.mpr hp
    rw [←names_lengths] at hn
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hn
    obtain ⟨z,k,hz,rfl⟩ := joint_iff.mp (names_iff.mp hw)
    exact ⟨z,k,hz,(label_size _ _ _).symm⟩
  rintro ⟨z,k,hz,rfl⟩
  exact roster_iff.mp (List.mem_map.mpr ⟨(_,k),hz.pool,rfl⟩)

theorem occurs_iff : Occurs l ↔ ∃ z k, Accept (shrink l) z k := by
  constructor
  · intro h
    obtain ⟨P,hp⟩ := List.exists_mem_of_ne_nil _
      (List.isEmpty_eq_false_iff.mp (Punch.occurs_iff.mpr h))
    obtain ⟨z,k,hz,_⟩ := with_iff.mp (Punch.periods_iff.mp hp)
    exact ⟨z,k,hz⟩
  rintro ⟨z,k,h⟩
  obtain ⟨_,hq,hl,hv,_⟩ := h.sound
  exact ⟨hq,_,_,hl,hv⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Accept.bounds
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Accept.sound
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.joint_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.label_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.with_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.occurs_iff
