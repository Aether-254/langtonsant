import ClassBlank

/-!
# Exact per-mask countertest for the translating-word classification
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

open Track.Spindle

/-- Skip standard masks before computing the potentially very large
    search. The second output is the first return in even strides. -/
def counter (l : List Bool) : Option (FiniteState × Nat) :=
  if (scan l).isSome then none
  else (Run.stream l).map (fun r => (ticket (shrink l) r.1,r.2))

def bad (l : List Bool) := (counter l).isSome

variable {l : List Bool} {f : FiniteState} {k : Nat}

theorem bad_iff : bad l=true ↔ Occurs l ∧ ¬Standard l := by
  rw [bad,counter]
  split
  · rename_i h
    simp [(scans l).mp h]
  rename_i h
  simp [←scans,Run.stream_iff,h]

theorem witness (h : counter l=some (f,k)) :
    let m := shrink l
    let P := tick (half m.length) k
    0<l.length ∧ (boxed f).Legit ∧ Pattern (boxed f) (stampAt m k) l ∧
    HighwayFrom f.toState 0 P (vector f.toState 0 P) ∧
    RootWord.LeastReadPeriod P (readColor f.toState) ∧ Minimal f.toState P ∧
    ¬EventuallyStandard f.toState := by
  rw [counter] at h
  split at h
  · contradiction
  rename_i hn
  cases he : Run.stream l with
  | none => simp [he] at h
  | some p =>
    obtain ⟨z,j⟩ := p
    simp only [he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨_,hl,hv,ha,ht,hr,hm⟩ := (Run.stream_valid he).sound
    refine ⟨hl,hv,ha,ht,hr,hm,?_⟩
    rintro ⟨T,u,_,hs⟩
    exact hn ((scans _).mpr ((signal hl ha).mpr (Span.signal_of_standard hs _ _ _ _)))

theorem forbidden (h : PeriodicIsStandard) (l : List Bool) : bad l=false := by
  cases he : counter l with
  | none => simp [bad,he]
  | some p =>
    obtain ⟨f,k⟩ := p
    obtain ⟨_,_,_,ht,_,hm,hn⟩ := witness he
    have hf : FiniteSupport f.toState.board := ⟨f.black,fun _ hp => of_decide_eq_true hp⟩
    exact (hn (h _ hf ⟨_,_,_,hm.1,ht⟩)).elim

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.bad_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.witness
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.forbidden
