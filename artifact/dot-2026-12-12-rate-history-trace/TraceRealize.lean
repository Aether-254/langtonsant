import TraceProject

/-!
# Every such projection is realized at each finite length
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

open Fit

/-- Absolute departures requested zero in the finite prefix. -/
def blanks (w : Nat → Bool) (T n : Nat) : List Nat :=
  ((List.range n).filter (fun i => !w i)).map (fun i => T+i)

def witness (s : State) (z : Box) (T : Nat) (w : Nat → Bool) (n : Nat) : Box :=
  pad s z (blanks w T n)

variable {s : State} {z : Box} {w : Nat → Bool} {T : Nat}

theorem blanks_iff {t n : Nat} :
    t ∈ blanks w T n ↔ ∃ i<n, w i=false ∧ T+i=t := by
  simp only [blanks,List.mem_map,List.mem_filter,List.mem_range,Bool.not_eq_true']
  exact ⟨fun ⟨i,⟨h,g⟩,e⟩ => ⟨i,h,g,e⟩,fun ⟨i,h,g,e⟩ => ⟨i,⟨h,g⟩,e⟩⟩

theorem Projection.realize (h : Projection s z T w) (n : Nat) :
    let p := witness s z T w n
    Covers p z ∧ Reads s p T w n := by
  obtain ⟨hp,he⟩ := padded s z (blanks w T n)
  refine ⟨hp,fun i hi => ?_⟩
  cases hw : w i
  · exact he _ (blanks_iff.mpr ⟨i,hi,hw,rfl⟩)
  have hb := ((h i).mp hw).1
  apply (pad_mark _ _ _ _).mpr
  refine ⟨hb,?_⟩
  intro t ht hc
  obtain ⟨j,_,hj,rfl⟩ := blanks_iff.mp ht
  have hs := (axis s T j i).mp (congrArg Direction.horizontal hc.2.2.1)
  have he' := (h j).mpr ⟨hc.1,i,hw,hs.symm⟩
  rw [hj] at he'
  contradiction

theorem Projection.limit (h : Projection s z T w) : Limit s w :=
  fun n => ⟨T,_,(h.realize n).2⟩

theorem LateProjection.beyond (h : LateProjection s z w) : Beyond s z w := by
  intro A n
  obtain ⟨T,ht,hg⟩ := h A
  exact ⟨T,ht,_,hg.realize n⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.blanks_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Projection.realize
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Projection.limit
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.LateProjection.beyond
