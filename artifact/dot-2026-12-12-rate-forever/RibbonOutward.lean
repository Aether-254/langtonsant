import RibbonCycle

/-!
# The four outward records in the first translating block

The first full period runs from departure t+417 through t+520.
The sample contains that entire block. The four record arrivals
all point outward relative to the drift, so no record phase can
be lost to an old edge of the enclosure.
-/

namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Entry Paint

variable {s : State} {a b c d : Int} {t i : Nat}

private def spots : List Nat := [13,46,56,103]

private theorem listed :
    (List.range 104).filter (fun i => decide (i=13 ∨ i=46 ∨ i=56 ∨ i=103))=spots := by
  decide +kernel

theorem Sample.spots (h : Sample s a b c d t) :
    events s a b c d (t+417) 104=[13,46,56,103] := by
  rw [show [13,46,56,103]=Ribbon.spots from rfl,←listed,events]
  apply List.filter_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  apply Bool.eq_iff_iff.mpr
  rw [Nat.add_assoc,h _ (by omega),decide_eq_true_eq,beat]
  omega

theorem Sample.rises (h : Sample s a b c d t) :
    rise s a b (t+417) 104=2 ∧ rise (rotateState .east s) c d (t+417) 104=2 := by
  let u := t+417
  have hx : columnTicks s a b u 104=
      (events s a b c d u 104).filter (fun i => arrivalX s (u+i)) := by
    rw [columnTicks,events,List.filter_filter]
    exact List.filter_congr (fun i _ => (record_axes s a b c d (u+i)).1.trans (Bool.and_comm _ _))
  have hy : columnTicks (rotateState .east s) c d u 104=
      (events s a b c d u 104).filter (fun i => !arrivalX s (u+i)) := by
    rw [columnTicks,events,List.filter_filter]
    exact List.filter_congr (fun i _ => (record_axes s a b c d (u+i)).2.trans (Bool.and_comm _ _))
  unfold u at hx hy
  rw [column_count,column_count,hx,hy,h.spots]
  simp only [List.filter_cons,arrival_shift s (t+417)]
  cases arrivalX s (t+417) <;> decide

private def headAfter (d : Direction) (l : List Bool) : Direction :=
  l.foldl (fun d c => turn c d) d

private theorem heading (s : State) (n : Nat) :
    headAfter s.dir (reads s n)=(run s n).dir := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [reads_cons,Nat.add_comm n 1,run_add]
    exact ih (step s)

set_option maxRecDepth 8192 in
private theorem signed (d : Direction) :
    spots.all (fun i => decide (along (headAfter d (arcWord.take (i+1))) (drift d)=2))=true := by
  cases d <;> decide +kernel

theorem outward (h : Portal (view s)) (hi : i∈([13,46,56,103] : List Nat)) :
    along (run s (i+1)).dir (drift s.dir)=2 := by
  have hn : i+1≤104 := by simp at hi;omega
  have hh := h.word
  rw [view_word] at hh
  have ht := List.all_eq_true.mp (signed s.dir) i hi
  rw [decide_eq_true_eq,←hh,reads,←List.map_take,List.take_range,Nat.min_eq_left hn] at ht
  rw [←heading]
  exact ht

theorem Sample.persists (h : Sample s a b c d t) (proof : Eight)
    (hs : InkRectangle s a b c d) (hw : ReadyAt s a b c d t)
    {j : Nat} (hj : t+417≤j) (hr : record s a b c d j=true) :
    record s a b c d (j+104)=true := by
  apply record_loop (h.physical proof hs hw).1 (by decide) hj hr
  by_cases hi : t+417+104≤j
  · exact .inl hi
  refine .inr ⟨Nat.le_of_eq h.rises.1,Nat.le_of_eq h.rises.2,?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hm : i∈events s a b c d (t+417) 104 :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),hr⟩
  rw [h.spots] at hm
  have hz := outward (h.portal proof hs hw) hm
  rwa [←run_add,←Nat.add_assoc] at hz

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.spots
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.rises
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.outward
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Sample.persists
