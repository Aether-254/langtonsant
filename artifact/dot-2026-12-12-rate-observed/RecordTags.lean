import RecordObserved

/-!
# Two tags recovered from time parity alone

Within each aligned window the horizontal record phases are either
[4,94] or [37,47]. The vertical phases are the other pair. No
drift or turn hypothesis is needed for this finite count.
-/
namespace LangtonsAnt.FinitePassage.Span

def columnTicks (s : State) (a b : Int) (U n : Nat) : List Nat :=
  (List.range n).filter (fun i => newColumn s a b (U+i))

theorem column_count (s : State) (a b : Int) (U n : Nat) :
    rise s a b U n=(columnTicks s a b U n).length := by
  induction n with
  | zero => simp [rise,columnTicks]
  | succ n ih =>
    rw [rise_add,ih]
    have hr : rise s a b (U+n) 1 = if newColumn s a b (U+n) then 1 else 0 := by
      rw [rise,width_step,Nat.add_sub_cancel_left]
    rw [hr]
    unfold columnTicks
    rw [List.range_succ,List.filter_append,List.length_append]
    cases h : newColumn s a b (U+n) <;> simp [h]

variable {s : State} {a b c d : Int} {U : Nat}

theorem PulseFrom.events (h : PulseFrom s a b c d U) :
    Span.events s a b c d U 104=Stencil.offsets := by
  rw [←Stencil.listed,Span.events]
  apply List.filter_congr
  intro i hi
  have hl := List.mem_range.mp hi
  apply Bool.eq_iff_iff.mpr
  rw [h i,standardPulse,Nat.mod_eq_of_lt hl]
  simp [Stencil.possible,Stencil.offsets]

theorem PulseFrom.tags (h : PulseFrom s a b c d U) :
    columnTicks s a b U 104=(if arrivalX s U then [4,94] else [37,47]) ∧
    columnTicks (rotateState .east s) c d U 104=(if arrivalX s U then [37,47] else [4,94]) := by
  have hx : columnTicks s a b U 104=
      (Span.events s a b c d U 104).filter (fun i => arrivalX s (U+i)) := by
    rw [columnTicks,Span.events,List.filter_filter]
    exact List.filter_congr (fun i _ => (record_axes s a b c d (U+i)).1.trans (Bool.and_comm _ _))
  have hy : columnTicks (rotateState .east s) c d U 104=
      (Span.events s a b c d U 104).filter (fun i => !arrivalX s (U+i)) := by
    rw [columnTicks,Span.events,List.filter_filter]
    exact List.filter_congr (fun i _ => (record_axes s a b c d (U+i)).2.trans (Bool.and_comm _ _))
  rw [hx,hy,h.events]
  simp only [Stencil.offsets,List.filter_cons,arrival_shift s U]
  cases h : arrivalX s U <;> decide

theorem PulseFrom.rises (h : PulseFrom s a b c d U) :
    rise s a b U 104=2 ∧ rise (rotateState .east s) c d U 104=2 := by
  rw [column_count,column_count,h.tags.1,h.tags.2]
  cases arrivalX s U <;> decide

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.column_count
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.events
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.tags
#print axioms LangtonsAnt.FinitePassage.Span.PulseFrom.rises
