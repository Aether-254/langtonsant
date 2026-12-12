import FiniteTrace
import Period126Verified

namespace LangtonsAnt.Wake
open Period104Certified

theorem TraceEq.symm {s t : State} (h : TraceEq s t) : TraceEq t s :=
  fun n => ⟨(h n).1.symm,(h n).2.1.symm,(h n).2.2.symm⟩

theorem TraceEq.standard {s t : State} (h : TraceEq s t) (hs : EventuallyStandard s) :
    EventuallyStandard t := by
  obtain ⟨T,v,hv,hh⟩ := hs
  exact ⟨T,v,hv,h.highway hh.1,fun n => (h (T+n)).2.2.symm.trans (hh.2 n)⟩

theorem period_below_126_of_finite_trace {s : State} {T P : Nat} {v : Point}
    (hf : FiniteInitialTrace s) (hp : 0<P) (hP : P<126) (h : HighwayFrom s T P v) :
    P=104 ∧ EventuallyStandard s := by
  obtain ⟨t,ht,he⟩ := (finite_trace_iff_finite_replay s).1 hf
  obtain ⟨hP',hs⟩ := period_below_126 ht hp hP (he.highway h)
  exact ⟨hP',he.symm.standard hs⟩

private theorem first_query_of_query (s : State) (n : Nat) (p : Point)
    (h : (run s n).pos=p) :
    ∃ i≤n, (run s i).pos=p ∧ ∀ j<i, (run s j).pos≠p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : ∃ j<n, (run s j).pos=p
    · obtain ⟨j,hjn,hjp⟩ := he
      obtain ⟨i,hij,hip,hi⟩ := ih j hjn hjp
      exact ⟨i,by omega,hip,hi⟩
    · exact ⟨n,by omega,h,fun j hj hp=>he ⟨j,hj,hp⟩⟩

/-- Every nonstandard short translating trajectory needs genuinely new
initial black cells arbitrarily late, outside every fixed finite set. -/
theorem nonstandard_short_needs_new_black {s : State} {T P : Nat} {v : Point}
    (hp : 0<P) (hP : P<126) (h : HighwayFrom s T P v)
    (hn : P≠104 ∨ ¬EventuallyStandard s)
    (U : Nat) (A : List Point) :
    ∃ i≥U, s.board (run s i).pos=true ∧ (run s i).pos∉A ∧
      ∀ j<i, (run s j).pos≠(run s i).pos := by
  have hinf : ¬FiniteInitialTrace s := by
    intro hf
    have hs := period_below_126_of_finite_trace hf hp hP h
    exact hn.elim (fun hx=>hx hs.1) (fun hx=>hx hs.2)
  let F := (List.range U).map (fun n => (run s n).pos)
  have hnew : ∃ n, s.board (run s n).pos=true ∧ (run s n).pos∉A++F := by
    apply Classical.byContradiction
    intro he
    apply hinf
    refine ⟨A++F,?_⟩
    intro n hb
    apply Classical.byContradiction
    intro hx
    exact he ⟨n,hb,hx⟩
  obtain ⟨n,hb,houtside⟩ := hnew
  let p := (run s n).pos
  obtain ⟨i,_,hi,hfirst⟩ := first_query_of_query s n p rfl
  have hUi : U≤i := by
    by_cases hu : i<U
    · have hm : p ∈ F := List.mem_map.2 ⟨i,List.mem_range.2 hu,hi⟩
      exact (houtside (List.mem_append_right A hm)).elim
    · omega
  refine ⟨i,hUi,?_,?_,?_⟩
  · exact hi ▸ hb
  · rw [hi]
    intro hm
    exact houtside (List.mem_append_left F hm)
  · simpa only [hi] using hfirst

#print axioms TraceEq.standard
#print axioms period_below_126_of_finite_trace
#print axioms nonstandard_short_needs_new_black

end LangtonsAnt.Wake
